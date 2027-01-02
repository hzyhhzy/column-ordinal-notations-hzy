import Bound.IndexOrder
/-! Arithmetic facts on the endpoints of all-star paths. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem asRay (A : World) :
    ∀ ⦃p i r j : A.N⦄, stars A p i r j → ray A p i r j := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h => ⟨true,h⟩

theorem rayUnique (A : World) :
    ∀ ⦃p i r x y : A.N⦄, ok A p → ray A p i r x → ray A p i r y → x=y := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro p i r x y s ⟨_,l⟩ ⟨_,r⟩
  exact (l.unique s.2.form r).1

theorem starHead (A : World) :
    ∀ ⦃p i r j : A.N⦄, ok A p → isHead A p i → stars A p i r j → isHead A p j ∧ headsAt A p r j := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i r j s h m
  have g := m.targetHead s.2.form h
  exact ⟨g,m.finish.mem (m.finish.lt_end g).1⟩

theorem starIndex (A : World) :
    ∀ ⦃p i r j : A.N⦄, ok A p → stars A p i r j → j=i ∨ A.pred lessIndex j i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ s h => Nat.eq_or_lt_of_le (h.index s.2.form)

theorem inactiveStart (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → isHead A p i → ¬ live A p (startE A i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h u => h.not_col (u.col s.2)

theorem pivotRoot (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q → stays A d p (source A d) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h => (show Weld _ _ _ _ _ _ _ _ _ _ _ _ from h.2.2.2).first



#print axioms pivotRoot

end
end BLBMS.Numeric
