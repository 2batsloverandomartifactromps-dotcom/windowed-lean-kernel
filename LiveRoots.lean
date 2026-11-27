import ConLeche.Frontend.ExportC

namespace WindowKernel
open ConLeche

/-- A sparse page covers 256 consecutive expression IDs. Its array contains
only live expressions, in ID order. An empty page is removed from the map. -/
private structure Page where
  values : Array Expr := #[]
  m0 : UInt64 := 0
  m1 : UInt64 := 0
  m2 : UInt64 := 0
  m3 : UInt64 := 0
  deriving Inhabited

/-- Count set bits in parallel, first per pair, then per nibble and byte. -/
@[inline] private def population (word : UInt64) : Nat :=
  let pairs : UInt64 := word - ((word >>> 1) &&& (0x5555555555555555 : UInt64))
  let nibbles : UInt64 := (pairs &&& (0x3333333333333333 : UInt64)) + ((pairs >>> 2) &&& (0x3333333333333333 : UInt64))
  let bytes : UInt64 := (nibbles + (nibbles >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  ((bytes * (0x0101010101010101 : UInt64)) >>> 56).toNat

@[inline] private def Page.position (p : @& Page) (id : Nat) : Bool × Nat :=
  let group := (id % 256) / 64
  let (mask, preceding) := match group with
    | 0 => (p.m0, 0)
    | 1 => (p.m1, population p.m0)
    | 2 => (p.m2, population p.m0 + population p.m1)
    | _ => (p.m3, population p.m0 + population p.m1 + population p.m2)
  let bit := (1 : UInt64) <<< (id % 64).toUInt64
  (mask &&& bit != 0, preceding + population (mask &&& (bit - 1)))

private def Page.toggle (p : Page) (id : Nat) : Page :=
  let bit := (1 : UInt64) <<< (id % 64).toUInt64
  match (id % 256) / 64 with
  | 0 => { p with m0 := p.m0 ^^^ bit }
  | 1 => { p with m1 := p.m1 ^^^ bit }
  | 2 => { p with m2 := p.m2 ^^^ bit }
  | _ => { p with m3 := p.m3 ^^^ bit }

structure LiveRoots where
  private pages : Std.HashMap Nat Page := {}

def LiveRoots.find? (roots : @& LiveRoots) (id : Nat) : Option Expr := do
  let p ← roots.pages[id / 256]?
  let (present, pos) := p.position id
  guard present
  p.values[pos]?

def LiveRoots.insert (roots : LiveRoots) (id : Nat) (e : Expr) : LiveRoots :=
  ⟨roots.pages.alter (id / 256) fun old =>
    let p := old.getD {}
    let (present, pos) := p.position id
    if present then some { p with values := p.values.set! pos e }
    else
      let p := p.toggle id
      some { p with values := p.values.insertIdx! pos e }⟩

def LiveRoots.erase (roots : LiveRoots) (id : Nat) : LiveRoots :=
  ⟨roots.pages.alter (id / 256) fun old => do
    let p ← old
    let (present, pos) := p.position id
    if !present then return p
    if p.values.size == 1 then none
    else
      let p := p.toggle id
      return { p with values := p.values.eraseIdx! pos }⟩

/-- Computed for occasional progress reports. -/
def LiveRoots.size (roots : LiveRoots) : Nat :=
  roots.pages.fold (fun n _ p => n + p.values.size) 0

end WindowKernel
