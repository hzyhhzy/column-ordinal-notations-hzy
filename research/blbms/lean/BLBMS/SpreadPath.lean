import BLBMS.Growth
/-! Preservation of the old geometry throughout a finite completion. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}

namespace Spread
variable (p : Spread a b F)
include p


theorem col (h : IsCol a x) : IsCol b (F x) := by
  induction p generalizing x with
  | base => exact h
  | add v _ ih => exact ih (v.col h)

theorem head (h : IsHead a x) : IsHead b (F x) := by
  induction p generalizing x with
  | base => exact h
  | add v _ ih => exact ih (v.ishead h)

theorem goal (h : IsHead a x) : dest b (F x)=F (dest a x) := by
  induction p generalizing x with
  | base => rfl
  | add v _ ih => rw [Function.comp_apply,ih (v.ishead h),v.goal h]; rfl

theorem ray {o : Bool} (q : Ray a x r y o) : Ray b (F x) (F r) (F y) o := by
  induction p generalizing x r y with
  | base => exact q
  | add v _ ih => exact ih (v.ray q)

theorem within (h : y<a.length) : Within b (F x) (F y) ↔ Within a x y := by
  induction p generalizing x y with
  | base => rfl
  | add v _ ih =>
    rw [Function.comp_apply,Function.comp_apply,ih (v.bound h),v.within h]

theorem mem (h : y<a.length) (u : x<a.length) : F y ∈ heads b (F x) ↔ y ∈ heads a x := by
  rw [head_spec,head_spec,p.within h,p.depth h,p.depth u]

theorem vis (h : y<a.length) : F x ∈ visible b (F y) ↔ x ∈ visible a y := by
  induction p generalizing x y with
  | base => rfl
  | add v _ ih =>
    rw [Function.comp_apply,Function.comp_apply,ih (v.bound h),v.vis h]

theorem ancestor (h : x<a.length) (w : Within b y (F x)) :
    ∃ z, Within a z x ∧ F z=y := by
  induction p generalizing x with
  | base => exact ⟨_,w,rfl⟩
  | add v _ ih =>
    obtain ⟨z,d,rfl⟩ := ih (v.bound h) w
    rcases v.cases (Nat.lt_trans d.1 d.bound) with ⟨k,_,rfl⟩|⟨e,r⟩
    · exact ⟨_,(v.within h).mp d,rfl⟩
    exact (v.disjoint e r d).elim

theorem terminal (h : x<a.length) (v : past a x=a.length) : past b (F x)=b.length := by
  rcases Nat.eq_or_lt_of_le (past_le b (F x)) with g|g
  · exact g
  have Q : F (a.length-1)+1=b.length := by
    have J := p.at_end
    generalize a.length=N at h J ⊢
    cases N with
    | zero => omega
    | succ => exact J
  have E := past_gt (p.bound h)
  have k : a.length-1<a.length := by omega
  have T : Within a x (a.length-1) := ⟨p.lt.mp (by omega),by omega⟩
  have := ((p.within k).mpr T).2
  omega

end Spread
end BLBMS
