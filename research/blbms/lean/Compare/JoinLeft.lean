import Compare.SharedBoundary
/-! The old terminal prefix lies on the left of the next translated root in a shared column. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}

theorem terminal_strip (A : Ordinary.Base O)
    (y : PickHeads O.a O.t O.t (Q++[(p,Tree.empty)])) :
    Strip O.proto O.t (O.t+1) O.v Q := by
  have m := representative y
  have l := (head_within m.mem).bound
  rw [A.len] at l
  have v : lastIx O.a O.t Q<O.v := m.later.trans_le (Nat.le_of_lt_succ l)
  have g := greedy_strip (U:=[]) (V:=Q) y v
  exact g.close (A.prefix.keeps A.form.toForm) A.tcol (fun _ h j => past_earlier_head h A.hmem j)

theorem left_ship (A : Ordinary.Base O) (u : k≤n)
    (s : Strip O.proto O.t (O.t+1) O.v Q) :
    Strip (O.pending n) (O.target k) (O.target k+1) (O.q+(k+1)*O.width)
      (Tree.mapCol (shiftVal (height O.a O.r) (k*O.dropAddr)) Q) := by
  have D := block_delivery A u
  have T := A.prefix.key.col A.tv A.tcol
  have m := s.ship D (fun _ _ => rfl) T (fun _ => D.mem A.qt T) (Nat.le.step A.qt)
  rw [←A.hole,A.len_pending, Ordinary.target,Nat.add_right_comm O.t]
  exact m

theorem join_left (A : Ordinary.Base O) (u : k+1≤n)
    (s : Strip O.proto O.t (O.t+1) O.v Q)
    (y : PickHeads (O.pending n) (O.target k) (O.q+(k+1)*O.width-1) V) :
    PickHeads (O.pending n) (O.target k) (O.target k)
      (Tree.mapCol (shiftVal (height O.a O.r) (k*O.dropAddr)) Q++V) := by
  apply (left_ship A ((Nat.le_succ k).trans u) s).before (Nat.lt_succ_self _) y
  rw [←A.hole]
  exact (A.pending k).col.bound

theorem pending_depth (A : Ordinary.Base O) (u : k≤n) :
    (cell (O.pending n) (O.target k)).depth=(cell O.proto O.t).depth+k*O.dropDepth := by
  have T := A.prefix.key.col A.tv A.tcol
  exact (block_delivery A u).depth A.qt T.bound

theorem join_depth (A : Ordinary.Base O) (u : k+1≤n) :
    (cell (O.pending n) (O.target k)).depth=(cell O.proto O.r).depth+(k+1)*O.dropDepth := by
  have w := pending_same A.toReady ((Nat.le_succ k).trans u)
  rw [←w.key.depth (A.pending k).col.bound,A.scale]

#print axioms join_left

end ScanRead
end BLBMS
