import BLBMS.Completion

open BLBMS

private def vertices : List Nat → Graph
  | d::a::s::g::rest => Cell.mk d a (s == 1) g :: vertices rest
  | _ => []

private def decode (s : String) : Graph :=
  if s.isEmpty then [] else vertices ((s.splitOn ",").map String.toNat!)

def main (args : List String) : IO Unit := do
  let f ← IO.FS.Handle.mk (args.headD "fixtures.txt") .read
  let mut k := 0
  let mut atoms := 0
  repeat
    let l ← f.getLine
    if l.isEmpty then break
    match l.trimAscii.toString.splitOn "|" with
    | ["seed",n,b] =>
      if seed n.toNat! != decode b then throw <| IO.userError s!"bad seed {n}"
    | [w,n,source,b,c,nins] =>
      let a := decode source
      if normalize (forget a) != a then
        throw <| IO.userError s!"scan mismatch {w}"
      if !(readable a n.toNat!) then
        throw <| IO.userError s!"invalid scope {w}"
      let raw := rawFS (normalize (forget a)) n.toNat!
      let u := complete nins.toNat! raw
      if u != some (decode b) then
        throw <| IO.userError s!"completion mismatch {w}/{n} ({nins} stars)\n{repr a}\n{repr raw}\n{repr u}\n{repr (decode b)}"
      if u.map normalize != some (decode c) || u.map canon != some (forget (decode c)) then
        throw <| IO.userError s!"normalization mismatch {w}/{n}"
      if nins.toNat! > 0 && (complete (nins.toNat! - 1) raw).isSome then
        throw <| IO.userError s!"wrong insertion count {w}/{n}"
      atoms := atoms + (decode b).length
    | _ => throw <| IO.userError s!"invalid test row {k+1}"
    k := k+1
    if k % 2000 == 0 then IO.println s!"passed {k}"
  IO.println s!"passed {k} rows, {atoms} output cells"
