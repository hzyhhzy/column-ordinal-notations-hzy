import Compare.DeliverCopies
/-! The root column and its successor meet the shared column exactly, even after further copies are appended. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}

theorem mount_end (A : Mount a b r l t e δ) (j : past a r<a.length) :
    past b t=past a r+e := by
  have u := A.source.inside
  have w := A.target.beginLt
  have m := A.target.inside
  apply le_antisymm (past_min (by omega) (A.bound j) ?_)
  · by_contra! z
    obtain ⟨x,g,h,d⟩ := A.late m (z.trans (A.bound j))
    have i := past_depth (show past b t<b.length from z.trans (A.bound j))
    rw [d,A.depth g h,A.base] at i
    have k := past_gap (A.source.beginLt.trans_le g) (show x<past a r by omega)
    omega
  rw [A.depth u j,A.base]
  exact Nat.add_le_add_right (past_depth j) _

theorem shared_end (A : Ordinary.Base O) (u : k+1≤n) (j : past O.proto O.r<O.proto.length) :
    past (O.pending n) (O.target k)=past O.proto O.r+(k+1)*O.width := by
  have T := (A.pending k).paste.toMount
  have g := mount_end T j
  have v := pending_same A.toReady u
  rw [←v.key.past_eq (by rw [g];exact T.bound j),g]

theorem shared_head (A : Ordinary.Base O) (u : k+1≤n) (m : x∈heads O.proto O.r)
    (l : O.q≤x) : x+(k+1)*O.width∈heads (O.pending n) (O.target k) := by
  have T := (A.pending k).paste.toMount
  have v := pending_same A.toReady u
  have b := (head_within m).bound
  exact (v.key.mem (T.bound b)).mp ((T.root_heads l b).mpr m)

theorem decoded_lt (s : Form a) (C : IsCol a r) (m : x∈heads a r) (e : Decodes a x p) :
    p<height a r := by
  obtain ⟨_,h,w,_⟩ := e.parentOf s (C.head m)
  rw [owner_equal m] at h
  rw [←w]; exact visible_lt h

def newRoot (p s : Nat) (U : Column) := U.map (fun x => (x.1,shift p s x.2))

theorem root_ship (A : Ordinary.Base O) (u : k+1≤n) (g : Strip O.proto O.r l h U)
    (z : O.q≤l) :
    Strip (O.pending n) (O.target k) (l+(k+1)*O.width) (h+(k+1)*O.width)
      (newRoot (height O.a O.r) ((k+1)*O.dropAddr) U) := by
  have D := block_delivery A u
  have C := (A.pending k).paste.source.col
  induction g with
  | nil => exact .nil
  | @cons l h x p H U m r w e b _ ih =>
    have y := z.trans r
    have F := C.head m
    have a1 : p<height O.proto O.r := decoded_lt A.old_ok.1.1.toForm C m e
    rw [←A.prefix.key.height A.rv] at a1
    have a2 := D.gets y F e
    rw [shiftVal,if_neg (not_le.mpr a1)] at a2
    refine .cons (shared_head A u m y) (Nat.add_le_add_right r _) (Nat.add_lt_add_right w _)
      a2 (D.body y F b) ?_
    rw [Nat.add_right_comm]
    exact ih (Nat.le.step y)

#print axioms root_ship

end ScanRead
end BLBMS
