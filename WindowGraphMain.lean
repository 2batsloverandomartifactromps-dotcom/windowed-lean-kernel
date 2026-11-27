import WindowGraph
import ConLeche.Driver.Graph
import Lean.Data.Json

open ConLeche ConLeche.Driver ConLeche.Frontend.Olean
open System

namespace WindowGraphMain

structure Request where
  root : ConLeche.Name
  searchPath : ConLeche.Frontend.Olean.SearchPath
  full : Bool

private def Request.parse (line : String) : Except String Request := do
  let json ← Lean.Json.parse line
  let root ← json.getObjValAs? String "root"
  let some name := parseModName root | throw s!"invalid module name: {root}"
  let paths ← json.getObjValAs? (Array String) "searchPath"
  let paths := paths.toList.map FilePath.mk
  unless !paths.isEmpty && paths.all FilePath.isAbsolute do
    throw "searchPath must contain absolute .olean search directories"
  let mode ← json.getObjValAs? String "mode"
  unless mode == "auto" || mode == "full" do throw "invalid module-check mode"
  return ⟨name, paths, mode == "full"⟩

/-- Do not allow untrusted module names to escape the snapshot's directory. -/
private def safePath (m : ConLeche.Name) : Bool :=
  let rec valid : ConLeche.Name → Bool
    | .anonymous => true
    | .num _ _ => false
    | .str p s => valid p && !s.isEmpty && s != "." && s != ".." &&
        !s.any (fun c => c == '/' || c == '\\' || c.toNat == 0)
  m != .anonymous && valid m

structure PartStamp where
  source : FilePath
  bytes : Nat

structure PartCopy extends PartStamp where
  contents : FilePath

structure ModuleCopy where
  directory : FilePath
  parts : List (Option PartCopy)

structure ModuleStamp where
  name : ConLeche.Name
  directory : FilePath
  parts : List (Option PartStamp)

abbrev Modules := Std.HashMap ConLeche.Name ModuleCopy

structure Resident where
  searchPath : ConLeche.Frontend.Olean.SearchPath
  packed : IO.FS.Handle
  layout : Array ModuleStamp
  memo : WindowGraph.Cache

private abbrev block := 1024 * 1024

private def copyBounded (input output : IO.FS.Handle) (limit : Option Nat) : IO Nat := do
  let mut size := 0
  repeat
    let length := (limit.map (fun cap => min block (cap - size + 1))).getD block
    let chunk ← input.read length.toUSize
    if chunk.isEmpty then break
    size := size + chunk.size
    if limit.any (size > ·) then throw (IO.userError "module snapshot byte budget exceeded")
    output.write chunk
  return size

private def copyPart (src dest : FilePath) (limit : Option Nat) : IO (Option PartCopy) := do
  unless ← src.pathExists do return none
  let real ← IO.FS.realPath src
  let metadata ← real.metadata
  unless metadata.type == .file do
    throw (IO.userError s!"expected a regular .olean part: {src}")
  if limit.any (metadata.byteSize.toNat > ·) then
    throw (IO.userError "module snapshot byte budget exceeded")
  let input ← IO.FS.Handle.mk real .read
  let output ← IO.FS.Handle.mk dest .write
  let copied ← copyBounded input output limit
  output.flush
  return some { source := real, bytes := copied, contents := dest }

private def requireOk {α ε : Type} [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def capture (destination : FilePath) (request : Request) (budget : Option Nat) : IO Modules := do
  let mut roots : Roots := { path := request.searchPath }
  let mut modules : Modules := {}
  let mut queue := [request.root]
  let mut remaining := budget
  repeat
    let m :: rest := queue | break
    queue := rest
    if modules.contains m then continue
    unless safePath m do throw (IO.userError s!"unsafe module file name: {m}")
    roots ← roots.resolve m
    let loc ← requireOk (← findModule roots m)
    let src ← IO.FS.realPath loc.dir
    IO.FS.createDirAll (modFile destination m "olean").parent.get!
    let mut parts := #[]
    for ext in ["olean", "olean.server", "olean.private"] do
      let part ← copyPart (modFile src m ext) (modFile destination m ext) remaining
      remaining := remaining.map (· - (part.map (·.bytes)).getD 0)
      parts := parts.push part
    let imports ← requireOk (← readImportsAt ⟨destination⟩ m)
    modules := modules.insert m ⟨src, parts.toList⟩
    queue := imports.toList.map (·.module) ++ queue
  return modules

/-- Compare a part while advancing the old packed cursor even after a mismatch. -/
private def comparePart (old : IO.FS.Handle) (stamp : PartStamp) (fresh : Option PartCopy) :
    IO Bool := do
  let candidate ← match fresh with
    | some f =>
      if f.source == stamp.source && f.bytes == stamp.bytes then
        some <$> IO.FS.Handle.mk f.contents .read
      else pure none
    | none => pure none
  let mut remaining := stamp.bytes
  let mut matching := candidate.isSome
  while remaining > 0 do
    let bytes ← old.read (min block remaining).toUSize
    if bytes.isEmpty then throw (IO.userError "truncated resident module snapshot")
    remaining := remaining - bytes.size
    if matching then
      if let some handle := candidate then
        matching := bytes == (← handle.read bytes.size.toUSize)
  if matching then
    if let some handle := candidate then return (← handle.read 1).isEmpty
  return false

private def unchanged (previous : Resident) (fresh : Modules) : IO (Std.HashSet ConLeche.Name) := do
  previous.packed.rewind
  let mut result : Std.HashSet ConLeche.Name := {}
  for module in previous.layout do
    let candidate := fresh[module.name]?.filter (·.directory == module.directory)
    let parts := (candidate.map (·.parts)).getD []
    let mut matching := candidate.isSome && parts.length == module.parts.length
    for (part, index) in module.parts.zipIdx do
      let current := parts[index]?.join
      let same ← match part with
        | none => pure current.isNone
        | some stamp => comparePart previous.packed stamp current
      matching := matching && same
    if matching then result := result.insert module.name
  return result

/-- Keep one unlinked read-only data file. The OS releases it even if the worker
exits abruptly. Named parts exist only while an active request is staged. -/
private def pack (nodes : Array Graph.Node) (modules : Modules) :
    IO (IO.FS.Handle × Array ModuleStamp) := do
  let (writer, path) ← IO.FS.createTempFile
  let reader ← try IO.FS.Handle.mk path .read finally IO.FS.removeFile path
  let mut layout := #[]
  for (m, _) in nodes do
    let some frozen := modules[m]? | throw (IO.userError s!"missing snapshot for {m}")
    let parts ← frozen.parts.mapM fun entry => do
      let some part := entry | return none
      let input ← IO.FS.Handle.mk part.contents .read
      unless (← copyBounded input writer (some part.bytes)) == part.bytes do
        throw (IO.userError "module snapshot changed during packing")
      IO.FS.removeFile part.contents
      return some part.toPartStamp
    layout := layout.push ⟨m, frozen.directory, parts⟩
  writer.flush
  return (reader, layout)

/-- Dirtiness only supplies cache candidates. The checked fold still visits every
node of the freshly validated graph with its current worker input. -/
private def candidates (nodes : Array Graph.Node) (previous : Resident) (modules : Modules) :
    IO (Std.HashMap ConLeche.Name WindowGraph.KernelMemo) := do
  let matching ← unchanged previous modules
  let order := Graph.kahn (Graph.depsOf (Graph.indexOf nodes) nodes)
  let mut seen : Std.HashSet ConLeche.Name := {}
  let mut dirty : Std.HashSet ConLeche.Name := {}
  let mut entries : Std.HashMap ConLeche.Name WindowGraph.KernelMemo := {}
  for position in order do
    let some (m, imports) := nodes[position]? | throw (IO.userError "invalid graph order")
    if seen.contains m || imports.any (fun i => !seen.contains i.module) then
      throw (IO.userError "invalid graph order")
    if !matching.contains m || imports.any (fun i => dirty.contains i.module) then
      dirty := dirty.insert m
    else if let some memo := previous.memo.lookup m then
      entries := entries.insert m memo
    seen := seen.insert m
  unless seen.size == nodes.size do throw (IO.userError "incomplete module graph order")
  return entries

private def run (request : Request) (jobs : Nat) (snapshotBudget : Option Nat)
    (cacheBudget : WindowGraph.CacheBudget) (directory : FilePath)
    (previous : Option Resident) : IO (Lean.Json × Resident) := do
  IO.FS.createDir directory
  let modules ← capture directory request snapshotBudget
  let graph ← Graph.graphOf ({ path := [directory] } : Roots) [request.root] jobs
  let (nodes, roots) ← requireOk (graph.mapError fun e => s!"module graph: {e}")
  let old := previous.filter fun s => !request.full && s.searchPath == request.searchPath
  let entries ← match old with
    | none => pure {}
    | some earlier => candidates nodes earlier modules
  let stderr ← IO.getStderr
  let verdict ← IO.withStdout stderr <|
    WindowGraph.checkAllG (OleanReads.ofPath roots) roots nodes (fun m => entries[m]?) jobs cacheBudget
  let result ← requireOk (verdict.mapError fun e => s!"module {e.1}: {e.2.1}")
  let (packed, layout) ← pack nodes modules
  let reply := Lean.Json.mkObj [
    ("ok", Lean.toJson true), ("root", Lean.toJson (toString request.root)),
    ("checked", Lean.toJson (result.checked.map toString)),
    ("reused", Lean.toJson (result.reused.map toString))]
  return (reply, ⟨request.searchPath, packed, layout, result.cache⟩)

private def remove (path : FilePath) : IO Unit := do
  if ← path.pathExists then IO.FS.removeDirAll path

private def serve (session : FilePath) (jobs : Nat) (snapshotBudget : Option Nat)
    (cacheBudget : WindowGraph.CacheBudget) : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let mut resident : Option Resident := none
  let mut next := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let directory := session / s!"request-{next}"
    next := next + 1
    let previous := resident
    resident := none
    let reply ← try
      let request ← IO.ofExcept (Request.parse line)
      let (reply, current) ← run request jobs snapshotBudget cacheBudget directory previous
      remove directory
      resident := some current
      pure reply
    catch error =>
      remove directory
      pure (Lean.Json.mkObj [("ok", Lean.toJson false), ("message", Lean.toJson (toString error))])
    output.putStrLn reply.compress
    output.flush
  return 0

def main (args : List String) : IO UInt32 := do
  unless args == ["--worker"] do
    IO.eprintln "usage: window-graph --worker  # one JSON request per stdin line"
    return 2
  let jobs := max 1 (((← IO.getEnv "LEAN_NUM_THREADS").bind String.toNat?).getD 1)
  let snapshotBudget ← match ← IO.getEnv "WINDOW_GRAPH_SNAPSHOT_BYTES" with
    | none => pure none
    | some raw =>
      match raw.toNat? with
      | some cap => pure (some cap)
      | none => throw (IO.userError "WINDOW_GRAPH_SNAPSHOT_BYTES must be an integer")
  let cacheBudget ← match ← IO.getEnv "WINDOW_GRAPH_CACHE_WORDS" with
    | none => pure ({} : WindowGraph.CacheBudget)
    | some raw =>
      let some cap := raw.toNat? | throw (IO.userError "WINDOW_GRAPH_CACHE_WORDS must be a positive integer")
      if cap == 0 then throw (IO.userError "WINDOW_GRAPH_CACHE_WORDS must be a positive integer")
      pure (WindowGraph.CacheBudget.ofTotal cap)
  IO.FS.withTempDir (serve · jobs snapshotBudget cacheBudget)

end WindowGraphMain

def main := WindowGraphMain.main
