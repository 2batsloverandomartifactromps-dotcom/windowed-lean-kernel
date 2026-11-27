import LiveRoots

open ConLeche WindowKernel

-- Compare the packed pages against a plain map with distinct expression values.
-- Exercise every rank, mixed update order, holes, overwrite and empty-page reuse.
def main : IO Unit := do
  let mut packed : LiveRoots := {}
  let mut reference : Std.HashMap Nat Expr := {}
  for pass in [:6] do
    for i in [:1280] do
      let id := (i * 733 + 63) % 1280
      if pass == 2 || pass == 4 || (pass == 1 && id % 3 == 0) then
        packed := packed.erase id
        reference := reference.erase id
      else if pass != 3 || id % 5 == 0 then
        let e := Expr.mkBvar (id + pass * 1280)
        packed := packed.insert id e
        reference := reference.insert id e
      if packed.find? id != reference[id]? then
        throw (IO.userError s!"lookup differs after updating {id} in pass {pass}")
    for id in [:1281] do
      if packed.find? id != reference[id]? then
        throw (IO.userError s!"lookup differs at {id} in pass {pass}")
    if packed.size != reference.size then throw (IO.userError "live count differs")
  IO.println "packed expression IDs match the reference map"
