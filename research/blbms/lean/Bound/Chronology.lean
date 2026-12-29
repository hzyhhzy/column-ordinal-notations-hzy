import Bound.Numeric
/-! Chronology in the arithmetic model. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

set_option linter.unusedSimpArgs false
theorem finalEvent (A : World) :
    ∀ ⦃p : A.N⦄, ok A p → ∃ e, last A p e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p h
  obtain ⟨e,u⟩ := h.2.last
  exact ⟨encode e,by simp only [total_encode]; exact ⟨trivial,u⟩⟩

theorem lastCases (A : World) :
    ∀ ⦃p e u : A.N⦄, ok A p → last A p u → live A p e → e = u ∨ precedes A p e u := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p e u h d v
  exact (d.2.cases h.2 v.2).imp_left fun j => v.1.symm.trans ((congrArg _ j).trans d.1)

theorem lastUnique (A : World) :
    ∀ ⦃p e u : A.N⦄, ok A p → last A p e → last A p u → e = u := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p e u h v d
  exact v.1.symm.trans ((congrArg _ (d.2.unique h.2 v.2)).trans d.1)

theorem earlierNe (A : World) :
    ∀ ⦃p e u : A.N⦄, precedes A p e u → e ≠ u := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro p e _ k rfl
  exact k.ne rfl

theorem earlierTrans (A : World) :
    ∀ ⦃p e u v : A.N⦄, precedes A p e u → precedes A p u v → precedes A p e v := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h m => h.trans m

theorem earlierTri (A : World) :
    ∀ ⦃p e u : A.N⦄, live A p e → live A p u → precedes A p e u ∨ e = u ∨ precedes A p u e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p e u v d
  exact (Event.trichotomy _ _ _).imp_right fun k =>
    k.imp_left fun j => v.1.symm.trans ((congrArg _ j).trans d.1)

theorem trimLast (A : World) :
    ∀ ⦃p e : A.N⦄, ok A p → last A p e → trim A p e = p := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p e h u
  rw [u.2.trim h.2]
  exact h.1

theorem endTrim (A : World) :
    ∀ ⦃p e : A.N⦄, ok A p → live A p e → last A (trim A p e) e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h u => ⟨u.1,u.2.terminal h.2⟩


#print axioms earlierTri

end
end BLBMS.Numeric
