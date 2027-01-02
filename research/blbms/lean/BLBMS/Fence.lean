import BLBMS.SpreadPath
/-! Cuts are measured before any fresh head inserted for the next
request. This also determines the correct end of a transported block. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}

namespace Spread
variable (p : Spread a b F)
include p


theorem fence_depth (h : x<a.length) : (cell b (fence F x)).depth=(cell a x).depth := by
  induction p generalizing x with
  | base => rw [fence_id]
  | add v _ ih =>
    rw [fence_comp,fence_leap]
    split
    · rename_i e
      rw [ih (by rw [v.len]; omega)]
      rcases Nat.eq_or_lt_of_le e with rfl|k
      · exact v.start
      exact (v.fixed.key.depth k).symm
    rename_i e
    rw [ih (by rw [v.len]; omega),←leap_upper (Nat.le_of_not_ge e),v.depth h]

theorem fence_col (h : IsCol a x) : fence F x=F x := by
  induction p generalizing x with
  | base => exact fence_id _
  | add v _ ih =>
    rw [fence_comp,fence_leap,Function.comp_apply]
    split
    · rename_i e
      have J := Nat.lt_of_le_of_ne e fun k => h.not_head (k.symm ▸ v.head)
      simpa only [leap_lower J] using ih (v.col h)
    rename_i e
    rw [←leap_upper (Nat.le_of_not_ge e),ih (v.col h)]

theorem fence_lt (h : x<a.length) : fence F x<b.length :=
  Nat.lt_of_le_of_lt (p.between _).2 (p.bound h)

theorem past_eq (h : x<a.length) : past b (F x)=fence F (past a x) := by
  have K := past_gt h
  have U : F x<fence F (past a x) := (p.locations _ _).mpr K
  rcases Nat.eq_or_lt_of_le (past_le a x) with e|e
  · rw [e,p.at_end,p.terminal h e]
  apply Nat.le_antisymm
  · apply past_min U (p.fence_lt e)
    rw [p.depth h,p.fence_depth e]
    exact past_depth e
  generalize E : past a x=n at K e U ⊢
  cases n with
  | zero => omega
  | succ n =>
    rw [fence]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ K) with rfl|k
    · exact past_gt (p.bound h)
    exact ((p.within (by omega : n<a.length)).mpr
      (show Within a x n from ⟨k,by omega⟩)).2

theorem safe (s : Safe a n) (e : n≤a.length) : Safe b (fence F n) := by
  intro x h m
  cases n with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n =>
    have t : x ≤ F n := Nat.le_of_lt_succ h
    apply Nat.le_of_not_lt; intro v
    rw [fence] at v
    have W : ∃ y, y ≤ n ∧ F y=x := by
      rcases Nat.eq_or_lt_of_le t with rfl|k
      · exact ⟨_,Nat.le_refl _,rfl⟩
      obtain ⟨z,W',rfl⟩ := p.ancestor e (show Within b x (F n) from ⟨k,by omega⟩)
      exact ⟨_,Nat.le_of_lt W'.1,rfl⟩
    obtain ⟨y,k,rfl⟩ := W
    have U := Nat.lt_of_le_of_lt k (show n<a.length from e)
    have R := p.monotone (s (Nat.lt_succ_of_le k) ((p.mark U).mp m))
    rw [p.past_eq U] at v
    exact Nat.not_lt_of_ge R v

#print axioms Spread.safe

end Spread
end BLBMS
