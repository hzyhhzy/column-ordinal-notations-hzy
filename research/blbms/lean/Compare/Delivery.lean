import Compare.Selection
/-! A map of a copied suffix acts on every complete side branch of the reading. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


variable {l δ : Nat} {σ : Nat → Nat}

/-- Depth changes by a constant, and each parent address changes by the same
    map throughout the copy. Extra heads between source vertices are allowed. -/
structure Delivery (a b : Graph) (l δ : Nat) (f σ : Nat → Nat) : Prop where
  col : ∀ ⦃x⦄, l≤x → IsCol a x → IsCol b (f x)
  depth : ∀ ⦃x⦄, l≤x → x<a.length → (cell b (f x)).depth=(cell a x).depth+δ
  nested : ∀ ⦃i⦄, l≤i → IsCol a (i+1) → f (i+1)=f i+1
  past : ∀ ⦃t⦄, l≤t → IsCol a t → IsCol a (BLBMS.past a t) →
    BLBMS.past b (f t)=f (BLBMS.past a t)
  mem : ∀ ⦃t x⦄, l≤t → IsCol a t → x∈heads a t → f x∈heads b (f t)
  lt : ∀ ⦃x y⦄, l≤x → x<y → f x<f y
  gets : ∀ ⦃x p⦄, l≤x → IsHead a x → Decodes a x p → Decodes b (f x) (σ p)

namespace Delivery
variable (D : Delivery a b l δ f σ)
include D

mutual
theorem columns {t d : Nat} {X : List Column} (u : PickCols a d t X) (v : l≤t) :
    PickCols b (d+δ) (f t) (Tree.mapCols σ X) := by
  match u with
  | .nil => exact .nil
  | @PickCols.cons _ _ _ Q X e h w g =>
    refine .cons (D.col v e) (by rw [D.depth v e.bound,h]) (line w v v e) ?_
    by_cases j : X=[]
    · rw [j];exact .nil
    have C : IsCol a (BLBMS.past a t) := by
      cases X with
      | nil => contradiction
      | cons => exact g.first.1
    rw [D.past v e C]
    exact columns g (Nat.le_trans v (Nat.le_of_lt (past_gt e.bound)))
termination_by structural u

theorem line {t j : Nat} {Q : Column} (u : PickHeads a t j Q)
    (v : l≤t) (z : l≤j) (c : IsCol a t) :
    PickHeads b (f t) (f j) (Tree.mapCol σ Q) := by
  match u with
  | .nil => exact .nil
  | @PickHeads.cons _ _ _ i p H Q e h w g s =>
    have L := Nat.le_trans z (Nat.le_of_lt h)
    refine .cons (D.mem v c e) (D.lt z h) (D.gets L (c.head e) w) ?_ (line s v L c)
    have m := columns g (Nat.le.step L)
    rw [map_cols,D.depth L (head_within e).bound,Nat.add_right_comm]
    by_cases j : H.cols=[]
    · rw [j];exact .nil
    have C : IsCol a (i+1) := by
      cases z' : H.cols with
      | nil => contradiction
      | cons => rw [z'] at g; exact g.first.1
    rwa [D.nested L C] at m
termination_by structural u
end

theorem body (L : l≤i) (e : IsHead a i) (u : BodyPick a i H) :
    BodyPick b (f i) (Tree.map σ H) := by
  unfold BodyPick at *
  rw [map_cols,D.depth L e.bound,Nat.add_right_comm]
  by_cases j : H.cols=[]
  · rw [j];exact .nil
  have C : IsCol a (i+1) := by
    cases z : H.cols with
    | nil => contradiction
    | cons => rw [z] at u;exact u.first.1
  rw [←D.nested L C]
  exact D.columns u (Nat.le.step L)

end Delivery

end BLBMS
