import BLBMS.LiftThread
/-! The embedding of the raw graph in its completion, including the
vertices hidden inside stars. This records only actual finite insertions. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}


inductive Spread : Graph → Graph → (Nat → Nat) → Prop
| base {a : Graph} (s : Coherent a) : Spread a a id
| add {a b u : Graph} {i w : Nat} {F : Nat → Nat} (v : Widen a u i w) (p : Spread u b F) : Spread a b (F ∘ leap i w)

def RangeOf (a : Graph) (F : Nat → Nat) (y : Nat) :=
  ∃ x, x<a.length ∧ F x=y

theorem Widen.clearAt_iff (v : Widen a b i w) (h : x<a.length) :
    ClearAt b (leap i w x) ↔ ClearAt a x := by
  constructor
  · intro f y e m
    exact f _ ((v.within h).mpr e) ((v.markEq (Nat.lt_trans e.1 h)).mp m)
  intro f y e m
  rcases v.cases (Nat.lt_trans e.1 e.bound) with ⟨z,k,rfl⟩|⟨l,r⟩
  · exact f _ ((v.within h).mp e) ((v.markEq k).mpr m)
  exact v.disjoint l r e

theorem Widen.covers (v : Widen a b i w) (h : x<b.length) (s : ClearAt b x)
    (r : Required b x) : ∃ y, y<a.length ∧ Required a y ∧ leap i w y=x := by
  rcases v.cases h with ⟨z,k,rfl⟩|⟨l,u⟩
  · refine ⟨_,k,?_,rfl⟩
    rcases vertex k with d|d
    · exact .inl (d.clear v.form)
    unfold Required at *
    rwa [v.markEq k,v.after d,v.leftEq d]
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact (v.redundant r).elim
  exact (s _ (v.hidden l u) v.fresh).elim

namespace Spread
variable (p : Spread a b F)
include p

theorem source : Coherent a := by cases p with
  | base s => exact s
  | add v => exact v.source

theorem result : Coherent b := by induction p with
  | base s => exact s
  | add _ _ ih => exact ih

theorem lt : F x<F y ↔ x<y := by
  induction p generalizing x y with
  | base => rfl
  | add v _ ih => rw [Function.comp_apply,Function.comp_apply,ih,leap_lt]

theorem le : F x≤F y ↔ x≤y := by have := p.lt (x:=y) (y:=x); omega

theorem eq : F x=F y ↔ x=y := by
  have := p.lt (x:=x) (y:=y)
  have := p.lt (x:=y) (y:=x)
  omega

theorem up (x : Nat) : x ≤ F x := by
  induction p generalizing x with
  | base => exact Nat.le_refl _
  | add v _ ih =>
    rw [Function.comp_apply]
    exact Nat.le_trans (by unfold leap; split <;> omega) (ih _)

theorem length : F a.length=b.length := by
  induction p with
  | base => rfl
  | add v _ ih =>
    rw [Function.comp_apply,leap_upper (Nat.le_of_lt v.head.bound),←v.len,ih]

theorem bound (h : x<a.length) : F x<b.length :=
  p.length ▸ p.lt.mpr h

theorem depth (h : x<a.length) : (cell b (F x)).depth=(cell a x).depth := by
  induction p generalizing x with
  | base => rfl
  | add v _ ih => rw [Function.comp_apply,ih (v.bound h),v.depth h]

theorem mark (h : x<a.length) : marked b (F x) ↔ marked a x := by
  induction p generalizing x with
  | base => rfl
  | add v _ ih => rw [Function.comp_apply,ih (v.bound h),v.markEq h]

theorem clear (h : x<a.length) : ClearAt b (F x) ↔ ClearAt a x := by
  induction p generalizing x with
  | base => rfl
  | add v _ ih => rw [Function.comp_apply,ih (v.bound h),v.clearAt_iff h]

theorem covers (h : x<b.length) (s : ClearAt b x) (r : Required b x) :
    ∃ y, y<a.length ∧ Required a y ∧ F y=x := by
  induction p generalizing x with
  | base => exact ⟨x,h,r,rfl⟩
  | @add a b u i w G v t ih =>
    obtain ⟨y,g,R,rfl⟩ := ih h s r
    obtain ⟨z,k,m,rfl⟩ := v.covers g ((t.clear g).mp s) R
    exact ⟨_,k,m,rfl⟩

end Spread
end BLBMS
