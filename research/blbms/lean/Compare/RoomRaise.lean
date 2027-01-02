import Compare.RoomPartner
/-! Move a singleton branch into the next return without changing its relative order. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace SeedRoom
open BTBMS (branch shiftVal)

theorem higher (n k : Nat) (l : 1≤n) :
    reparent 1 2 (.node [branch n k]) = .node [branch (n+1) k] := by
  induction k generalizing n with
  | zero =>
    simp [reparent,branch,Tree.empty,Tree.map,Tree.mapCols,Tree.mapCol,shiftVal,l]
  | succ k ih =>
    have h := ih (n+1) (by omega)
    unfold reparent at *
    simp only [branch,Tree.map,Tree.mapCols,Tree.mapCol] at h ⊢
    simp only [shiftVal,show 2-1=1 by decide,if_pos l] at h ⊢
    rw [Tree.node.injEq] at h
    rw [h]

theorem raise (D : Multiple b k f) (u : ReturnAt b x)
    (h : y∈heads b 1) (l : y<x) (q : BodyPick b y (.node [branch 1 m])) :
    PickHeads b 1 1 (branch 0 (m+2)) := by
  obtain ⟨z,e,Z⟩ := partner D u h l
  have U := Appends.first D.done.1.scope ((rowB D).head u.whereAt) u.child u.deeper
  rw [owner_equal u.whereAt] at U
  have T := U.succ
  rw [htB D] at T
  have P := Z.lift q
  rw [owner_equal h,owner_equal e,htB D,T,higher _ _ (by decide)] at P
  have g := Decodes.of_star D.done.1.toForm Z.top Z.via (by
    rw [owner_equal h,owner_equal e]; exact Nat.lt_succ_of_lt (head_mem u.whereAt).1)
  rw [owner_equal h,htB D] at g
  rw [branch,branch]
  exact .cons u.whereAt (head_mem u.whereAt).1 ⟨0,htA D,.inl u.below⟩
    (.cons u.child u.deeper (.cons e (head_mem e).1 g P .nil) .nil) .nil

end SeedRoom

end BLBMS
