import Bound.FiniteKeys
/-! A post substitution at the bare terminal event gives just its supplied frame. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem bareData (A : World) :
    ∀ ⦃p i : A.N⦄, bare A p i → last A p (slotE A i) ∧ isHead A p i ∧ ¬markedAt A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩

theorem starData (A : World) :
    ∀ ⦃p i : A.N⦄, starEnd A p i → last A p (slotE A i) ∧ isHead A p i ∧ markedAt A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h => h

theorem bareEq (A : World) :
    ∀ ⦃p q i : A.N⦄, subread A p q → bare A p i → bare A q i → p=q := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro p q i ⟨j,k,v⟩ h t
  have u := v.same.take
  have n := t.2.2.2.trans h.2.2.2.symm
  rw [List.take_length,n,List.take_length] at u
  have a := (v.same.key.site_eq t.2.1.bound)
  have c : (total Frame p).tip = (total Frame q).tip :=
    (h.1.base v.left).symm.trans (a.trans (t.1.base v.right))
  have s := (h.1.heads v.left h.2.1).2.1.trans (t.1.heads v.right t.2.1).2.1.symm
  exact j.symm.trans ((congrArg encode (show total Frame p=total Frame q from
    by
      generalize total Frame p = m, total Frame q = l at u c s ⊢
      cases m; cases l; simp_all only [Frame.mk.injEq, and_self])).trans k)



#print axioms bareEq

end
end BLBMS.Numeric
