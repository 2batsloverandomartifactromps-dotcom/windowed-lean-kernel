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

structure PartCopy where
  source : FilePath
  contents : FilePath

structure ModuleCopy where
  directory : FilePath
  parts : List (Option PartCopy)

abbrev Modules := Std.HashMap ConLeche.Name ModuleCopy

structure Resident where
  directory : FilePath
  searchPath : ConLeche.Frontend.Olean.SearchPath
  modules : Modules
  memo : WindowGraph.Cache

private def copyPart (src dest : FilePath) : IO (Option PartCopy) := do
  unless ← src.pathExists do return none
  let real ← IO.FS.realPath src
  unless (← real.metadata).type == .file do
    throw (IO.userError s!"expected a regular .olean part: {src}")
  let input ← IO.FS.Handle.mk real .read
  let output ← IO.FS.Handle.mk dest .write
  repeat
    let chunk ← input.read (1024 * 1024)
    if chunk.isEmpty then break
    output.write chunk
  output.flush
  return some ⟨real, dest⟩

private def requireOk {α ε : Type} [ToString ε] (result : Except ε α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError (toString error))

private def capture (destination : FilePath) (request : Request) : IO Modules := do
  let mut roots : Roots := { path := request.searchPath }
  let mut modules : Modules := {}
  let mut queue := [request.root]
  repeat
    let m :: rest := queue | break
    queue := rest
    if modules.contains m then continue
    unless safePath m do throw (IO.userError s!"unsafe module file name: {m}")
    roots ← roots.resolve m
    let loc ← requireOk (← findModule roots m)
    let src ← IO.FS.realPath loc.dir
    IO.FS.createDirAll (modFile destination m "olean").parent.get!
    let parts ← ["olean", "olean.server", "olean.private"].mapM fun ext =>
      copyPart (modFile src m ext) (modFile destination m ext)
    let imports ← requireOk (← readImportsAt ⟨destination⟩ m)
    modules := modules.insert m ⟨src, parts⟩
    queue := imports.toList.map (·.module) ++ queue
  return modules

private def sameBytes (a b : FilePath) : IO Bool := do
  if (← a.metadata).byteSize != (← b.metadata).byteSize then return false
  let left ← IO.FS.Handle.mk a .read
  let right ← IO.FS.Handle.mk b .read
  repeat
    let x ← left.read (1024 * 1024)
    let y ← right.read (1024 * 1024)
    if x != y then return false
    if x.isEmpty then return true
  return false

private def partSame (a b : Option PartCopy) : IO Bool := do
  match a, b with
  | none, none => return true
  | some x, some y =>
    if x.source == y.source then sameBytes x.contents y.contents else return false
  | _, _ => return false

private def moduleSame (a b : ModuleCopy) : IO Bool := do
  if a.directory != b.directory then return false
  if a.parts.length != b.parts.length then return false
  for (x, y) in a.parts.zip b.parts do
    unless ← partSame x y do return false
  return true

private def unchanged (old : Option Resident) (m : ConLeche.Name) (fresh : ModuleCopy) : IO Bool :=
  match old.bind (fun s => s.modules[m]?) with
  | none => pure false
  | some earlier => moduleSame earlier fresh

private def run (request : Request) (jobs : Nat) (directory : FilePath)
    (previous : Option Resident) : IO (Lean.Json × Resident) := do
  IO.FS.createDir directory
  let modules ← capture directory request
  let graph ← Graph.graphOf ({ path := [directory] } : Roots) [request.root] jobs
  let (nodes, roots) ← requireOk (graph.mapError fun e => s!"module graph: {e}")
  let order := Graph.kahn (Graph.depsOf (Graph.indexOf nodes) nodes)
  let old := previous.filter fun s => !request.full && s.searchPath == request.searchPath
  let mut dirty : Std.HashSet ConLeche.Name := {}
  let mut memo : WindowGraph.Cache := {}
  let mut checked : Array String := #[]
  let mut reused : Array String := #[]
  let stderr ← IO.getStderr
  for position in order do
    let some (m, imports) := nodes[position]? | throw (IO.userError "invalid graph order")
    let some fresh := modules[m]? | throw (IO.userError s!"missing snapshot for {m}")
    let invalid ← if imports.any (fun i => dirty.contains i.module) then pure true
      else not <$> unchanged old m fresh
    if invalid then dirty := dirty.insert m
    let cached := if invalid then none else old.bind (fun s => s.memo.lookup m)
    let verdict ← IO.withStdout stderr <|
      WindowGraph.checkModuleG (OleanReads.ofPath roots) roots m cached jobs
    let result ← requireOk (verdict.mapError fun e => s!"module {m}: {e.1}")
    if result.reused then reused := reused.push (toString m)
    else checked := checked.push (toString m)
    memo := memo.remember m result.memo
  let reply := Lean.Json.mkObj [
    ("ok", Lean.toJson true), ("root", Lean.toJson (toString request.root)),
    ("checked", Lean.toJson checked), ("reused", Lean.toJson reused)]
  return (reply, ⟨directory, request.searchPath, modules, memo⟩)

private def remove (path : FilePath) : IO Unit := do
  if ← path.pathExists then IO.FS.removeDirAll path

private def serve (session : FilePath) (jobs : Nat) : IO UInt32 := do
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
      let (reply, current) ← run request jobs directory previous
      previous.forM (fun s => remove s.directory)
      resident := some current
      pure reply
    catch error =>
      previous.forM (fun s => remove s.directory)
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
  IO.FS.withTempDir (serve · jobs)

end WindowGraphMain

def main := WindowGraphMain.main
