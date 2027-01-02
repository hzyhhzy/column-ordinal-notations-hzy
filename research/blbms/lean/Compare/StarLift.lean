import Compare.StarTable
/-! Lifting a complete read along an arbitrary all-star path preserves the exact ordinary BTBMS key. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


open BTBMS (relKey shiftVal)

theorem eachLabel {α β γ : Type} (f : α → β) (g : β → γ) (h : α → γ)
    (p : ∀ a, g (f a)=h a) (F : Tree α) : Tree.map g (Tree.map f F) = Tree.map h F := by
  match F with
  | .node [] => rfl
  | .node ([]::ds) =>
    have u := eachLabel f g h p (.node ds)
    simp only [Tree.map,Tree.node.injEq] at u
    simp only [Tree.map,Tree.mapCols,Tree.mapCol,u]
  | .node (((a,X)::xs)::ds) =>
    have u := eachLabel f g h p (.node (xs::ds))
    have v := eachLabel f g h p X
    simp only [Tree.map,Tree.mapCols,Tree.node.injEq,List.cons.injEq] at u
    simp only [Tree.map,Tree.mapCols,Tree.mapCol,u.1,u.2,v,p]
termination_by sizeOf F
decreasing_by all_goals (simp_wf <;> omega)

def reparent (r t : Nat) (H : Forest) := Tree.map (shiftVal r (t-r)) H

theorem relKey_reparent (v : r≤t) (H : Forest) :
    relKey t (reparent r t H) = relKey r H := by
  apply eachLabel
  intro i
  simp only [shiftVal]
  split <;> split <;> split <;> first | omega | rfl | congr 1 <;> omega

namespace StarRows
variable (T : StarRows a h k)
include T

theorem rises : height a (owner a h)≤height a (owner a k) := by
  have v := T.via.origin T.ok.1.toForm
  rw [T.top.site_eq] at v
  rcases v with v|v
  · rw [v.1]; exact Nat.le_refl _
  exact Nat.le_of_lt (visible_lt v)

theorem action : Acts a a (owner a h) (Rim a h) (rebase a h k)
    (shiftVal (height a (owner a h)) (height a (owner a k)-height a (owner a h))) := by
  refine ⟨?_,?_,?_⟩
  · intro n l;unfold shiftVal;split <;> omega
  · rw [root];have := T.rises;rw [shiftVal,if_pos (Nat.le_refl _)];omega
  intro i m
  have j := (visible_mem.mp m).1
  rw [early j,shiftVal,if_neg (Nat.not_le_of_lt (show height a i<height a (owner a h) from visible_lt m))]
  exact ⟨.inl (Nat.le_of_lt j),rfl⟩

theorem lift (p : BodyPick a h H) :
    BodyPick a k (reparent (height a (owner a h)) (height a (owner a k)) H) :=
  T.bundle.read T.action p

theorem sameKey (p : BodyPick a h H) :
    ∃ J, BodyPick a k J ∧ relKey (height a (owner a k)) J=relKey (height a (owner a h)) H :=
  ⟨_,T.lift p,relKey_reparent T.rises _⟩
end StarRows
#print axioms StarRows.sameKey
end BLBMS
