import BLBMS.Overlay
/-! If a request acquires leading stars, the first of them has
the same parent and the same owner as the transported request. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}

namespace Spread
variable (p : Spread a b F)
include p


theorem owner_head (h : IsHead a x) : owner b (F x)=F (owner a x) :=
  owner_equal ((p.mem h.bound (h.ownerCol p.source.scope).bound).mpr (h.at_owner p.source.scope))

theorem parent_head (h : IsHead a x) : parent b (F x)=F (parent a x) := by
  induction p generalizing x with
  | base => rfl
  | add v _ ih => rw [Function.comp_apply,ih (v.ishead h),v.parent h]; rfl

theorem gap (h : IsHead a x) (e : fence F x<F x) :
    IsHead b (fence F x) ∧ marked b (fence F x) ∧ owner b (fence F x)=F (owner a x) ∧
      parent b (fence F x)=F (parent a x) := by
  induction p generalizing x with
  | base => rw [fence_id] at e; exact (Nat.lt_irrefl _ e).elim
  | @add a b u i w G v q ih =>
    rw [fence_comp,Function.comp_apply] at e
    rw [fence_comp,Function.comp_apply,Function.comp_apply]
    by_cases k : x=i
    · subst x
      rw [fence_leap,if_pos (Nat.le_refl _)] at e ⊢
      rw [←v.newCol,←v.newParent]
      rcases Nat.eq_or_lt_of_le (q.between i).2 with E|E
      · rw [E]
        exact ⟨q.head v.newHead,(q.mark v.newHead.bound).mpr v.fresh,
          q.owner_head v.newHead,q.parent_head v.newHead⟩
      exact ih v.newHead E
    have t : fence (leap i w) x=leap i w x := by
      rw [fence_leap]; unfold leap; split <;> split <;> omega
    rw [t] at e ⊢
    rw [←v.owner h.bound h.pos,←v.parent h]
    exact ih (v.ishead h) e

end Spread
end BLBMS
