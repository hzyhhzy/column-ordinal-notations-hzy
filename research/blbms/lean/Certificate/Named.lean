import Certificate.Canonical

/-! The specific minimum-code copy in models satisfying true arithmetic.
A finite set of purely arithmetical axioms suffices. -/
namespace BLBMS.Number
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open scoped Classical
set_option autoImplicit false
noncomputable section

open OmegaY.PTO OmegaY.PTO.Gap
variable {M : ThreeSort.Model}

theorem transferred_linear (A : World) : IsStrictTotalOrder A.N (A.pred (indexOf index)) := by
  refine { irrefl := ?_, trans := ?_, trichotomous := ?_ }
  · apply transfer (P:=fun A => ∀ i j, ¬A.pred (indexOf index) i j →
      ¬A.pred (indexOf index) j i → i=j)
    · arith_form
    change ∀ i j, ¬standard (indexOf index) i j →
      ¬standard (indexOf index) j i → i=j
    rw [standard_lt];exact fun i j u v => ((tri i j).resolve_left u).resolve_right v
  · apply transfer (P:=fun A => ∀ i, ¬A.pred (indexOf index) i i)
    · arith_form
    change ∀ i, ¬standard (indexOf index) i i
    rw [standard_lt]; exact no_self
  · apply transfer (P:=fun A => ∀ i j k, A.pred (indexOf index) i j →
      A.pred (indexOf index) j k → A.pred (indexOf index) i k)
    · arith_form
    change ∀ i j k, standard (indexOf index) i j →
      standard (indexOf index) j k → standard (indexOf index) i k
    rw [standard_lt];exact fun _ _ _ => trans

theorem named (m : Numeric M) (a : LevelCA M 1) (t : History.TrueArithmetic M) :
    WO M canonical.declared := by
  letI := M.num
  obtain ⟨R,_⟩ := m.pa
  have v := transferred_linear (GapStudy.ThreeSort.Local.Arith.model R t)
  have H := GapStudy.ThreeSort.Local.Obj.BLBMS.uniform.semantic M m a t
  rw [WO,min_iff m]
  refine ⟨{ irrefl := fun x e => v.irrefl x.val e
            trans := fun x y z => v.trans x.val y.val z.val
            trichotomous := fun x y u w => Subtype.ext (v.trichotomous x.val y.val u w) },?_⟩
  intro P p g x d
  have part : Definable M.pred P (fun y => Descent.inside M.pred canonical.declared.dom y) :=
    Template.unary (i:=0) (Definable₂.rel M.pred P (indexOf canonical.domain_code) 0 0)
  have Z := m.closed p (part.and (Definable.predicate M.pred P).neg).neg
  have Q := H _ Z
  by_contra w
  apply Q _ x ⟨d,w⟩
  intro i ih u
  exact u.2 (g i u.1 fun j z q => Classical.byContradiction fun l => ih j q ⟨z,l⟩)

theorem named_finite :
    ∃ s : Set Formula, s.Finite ∧ s ⊆ numberTruth ∧
      Fragments.proven Primitive.reading (Tagged.T 1 ∪ liftFormula '' s) canonical := by
  obtain ⟨s,b,c,h⟩ := History.finite (r:=1)
    (p:=Descent.declaredWO canonical.declared.dom canonical.declared.rel)
    (fun _ m a t => (WO_iff m _).mpr (named m a t))
  refine ⟨s,b,c,?_⟩
  change Derives (calculus base woAll) _ (wo canonical.declared)
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D ne g d
  obtain ⟨i,a⟩ := (Tagged.T_models (d:=1) ne).mp (fun _ z => d _ (.inl z))
  apply (lift_valid i ne _).mpr
  exact h (Tagged.model i) ((base_iff i ne).mp g) a
    (fun q v => (lift_valid i ne q).mp (d _ (.inr ⟨q,v,rfl⟩)))

#print axioms named_finite
#print axioms transferred_linear
#print axioms named
end
end BLBMS.Number
