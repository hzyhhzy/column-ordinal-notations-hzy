import BLBMS.Syntax

/-!
The physical expansion rules with fixed references.  In the ordinary
case the two slices [T,v) and [q,T) are alternated.  T in one copy
is the same column vertex as R in the next.  Their combined length
is v-q, independently of the copy number.
-/
namespace BLBMS
set_option autoImplicit false

/-- The partner corresponding to a head before the cut. -/
def matchAt (a : Graph) (r t i x : Nat) : Nat :=
  let k := (heads a r).idxOf x
  (partners a r t i)[k]?.getD 0

/-- Move a cell through k copies.  The address shift applies only
to heads with a parent at or above the root address. -/
def carry (r dist deep k : Nat) (change : Nat → Nat) (z : Cell) : Cell :=
  if k = 0 then z
  else if z.column then col (z.depth + k * deep)
  else ⟨z.depth + k * deep, if r ≤ z.addr then z.addr + k * dist else z.addr,
         z.star, change z.goal⟩

structure Ordinary where
  a : Graph
  v : Nat
  t : Nat
  r : Nat
  q : Nat
  deriving Repr

def ordinaryData (a : Graph) : Ordinary :=
  let v := a.length - 1
  let t := owner a v
  let r := parent a v
  let g := (cell a v).goal
  ⟨a,v,t,r,if g == r then past a r else g⟩

namespace Ordinary

def width (o : Ordinary) := o.v - o.q

/-- Goal in the k-th copy, including a column-end reference. -/
def shift (o : Ordinary) (k x : Nat) : Nat :=
  if k == 0 || x < o.r then x
  else if x == o.r then o.t + (k-1) * o.width
  else if o.q ≤ x then x + k * o.width
  else matchAt o.a o.r o.t o.v x + (k-1) * o.width

def move (o : Ordinary) (k : Nat) : Cell → Cell :=
  let r := (cell o.a o.v).addr
  let dist := (visible o.a o.t).length - r
  let deep := (cell o.a o.t).depth - (cell o.a o.r).depth
  carry r dist deep k (o.shift k)

def left (o : Ordinary) (k : Nat) :=
  (part o.a o.t o.v).map (o.move k)

def right (o : Ordinary) (k : Nat) :=
  (part o.a o.q o.t).map (o.move (k+1))

def raw (o : Ordinary) (n : Nat) : Graph :=
  o.a.take o.t ++ (List.range n).flatMap fun k => o.left k ++ o.right k

/-- Before completion: keep the last auxiliary column. -/
def pending (o : Ordinary) (n : Nat) : Graph := o.raw n ++ o.left n

@[simp] theorem raw_zero (o : Ordinary) : o.raw 0 = o.a.take o.t := by
  simp [raw]

theorem raw_succ (o : Ordinary) (n : Nat) :
    o.raw (n+1) = o.pending n ++ o.right n := by
  simp [pending, raw, List.range_succ, List.append_assoc]

theorem pending_succ (o : Ordinary) (n : Nat) :
    o.pending (n+1) = o.pending n ++ (o.right n ++ o.left (n+1)) := by
  rw [pending,raw_succ,List.append_assoc]

theorem raw_pending (o : Ordinary) (n : Nat) : o.raw n <+: o.pending n :=
  ⟨o.left n,rfl⟩

theorem nested (o : Ordinary) {n m : Nat} (l : n ≤ m) : o.raw n <+: o.raw m := by
  induction l with
  | refl => exact List.prefix_rfl
  | @step m _ ih =>
    rw [raw_succ, pending, List.append_assoc]
    exact ih.trans ⟨_, rfl⟩

end Ordinary

/-- e directly contains the terminal empty column; w is the size
of its block with that column omitted. -/
structure Special where
  a : Graph
  e : Nat
  v : Nat
  deriving Repr

def specialData (a : Graph) : Special :=
  let v := a.length - 1
  ⟨a,owner a v,v⟩

namespace Special

def width (s : Special) := s.v - s.e

def extra (s : Special) : Nat :=
  if (heads s.a (owner s.a s.e)).length == 1 then 1 else 0

def block (s : Special) (k : Nat) : Graph :=
  (part s.a s.e s.v).map fun z =>
    if z.column || z.goal < s.e then z
    else {z with goal := z.goal + k * s.width}

def copies (s : Special) (n : Nat) := s.a.take s.e ++ (List.range n).flatMap s.block

def raw (s : Special) (n : Nat) : Graph := s.copies (n+s.extra)

theorem copies_succ (s : Special) (n : Nat) :
    s.copies (n+1) = s.copies n ++ s.block n := by
  simp [copies, List.range_succ, List.append_assoc]

theorem raw_succ (s : Special) (n : Nat) :
    s.raw (n+1) = s.raw n ++ s.block (n+s.extra) := by
  rw [raw, Nat.add_right_comm, copies_succ]
  rfl

theorem nested (s : Special) {n m : Nat} (l : n ≤ m) : s.raw n <+: s.raw m := by
  induction l with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    rw [raw_succ]
    exact ih.trans ⟨_,rfl⟩

end Special

def rawFS (a : Graph) (n : Nat) : Graph :=
  let v := a.length - 1
  let z := cell a v
  if z.depth == 0 then a.take v
  else if z.column then (specialData a).raw n
  else (ordinaryData a).raw n

theorem raw_nested (a : Graph) {n m : Nat} (l : n ≤ m) :
    rawFS a n <+: rawFS a m := by
  unfold rawFS
  dsimp only
  split
  · exact List.prefix_rfl
  split
  · exact Special.nested _ l
  · exact Ordinary.nested _ l

end BLBMS
