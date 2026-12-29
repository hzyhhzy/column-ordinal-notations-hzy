import Bound.FitLaws
/-! There is an internal bound on the codes of all active events. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem key_bound (A : World) :
    ∀ ⦃p : A.N⦄, ok A p → ∃ n, ∀ e, live A p e → A.pred lessIndex e n := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p h
  obtain ⟨n,k⟩ := has_bound (total Frame p).a.length (fun i => encode (Event.start i))
  obtain ⟨m,j⟩ := has_bound (total Frame p).a.length (fun i => encode (Event.slot i))
  refine ⟨max n m,?_⟩
  intro e v
  have t := v.2.bound h.2
  rw [← v.1]
  cases u : total Event e with
  | start i =>
    rw [u] at t
    exact Nat.lt_of_lt_of_le (k i t) (le_max_left _ _)
  | slot i =>
    rw [u] at t
    exact Nat.lt_of_lt_of_le (j i t) (le_max_right _ _)



#print axioms key_bound

end
end BLBMS.Numeric
