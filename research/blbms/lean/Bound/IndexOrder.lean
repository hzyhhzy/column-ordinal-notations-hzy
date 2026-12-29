import Bound.EventLaws
/-! Elementary order reasoning in the arithmetic sort. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem indexTrans (A : World) :
    ∀ ⦃i j k : A.N⦄, A.pred lessIndex i j → A.pred lessIndex j k → A.pred lessIndex i k := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ => Nat.lt_trans

theorem indexNe (A : World) :
    ∀ ⦃i j : A.N⦄, A.pred lessIndex i j → i ≠ j := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ => Nat.ne_of_lt

theorem indexCompare (A : World) :
    ∀ ⦃i j : A.N⦄, A.pred lessIndex i j ∨ i=j ∨ A.pred lessIndex j i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact Nat.lt_trichotomy

theorem indexNot (A : World) :
    ∀ ⦃i j : A.N⦄, ¬A.pred lessIndex i j ↔ i=j ∨ A.pred lessIndex j i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro i j; omega

theorem indexOpp (A : World) :
    ∀ ⦃i j : A.N⦄, A.pred lessIndex i j → ¬A.pred lessIndex j i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro i j; omega

theorem indexSelf (A : World) :
    ∀ ⦃i : A.N⦄, ¬A.pred lessIndex i i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact Nat.lt_irrefl

theorem indexSucc (A : World) :
    ∀ ⦃i j : A.N⦄, A.pred lessIndex i (A.raw.S j) ↔ A.pred lessIndex i j ∨ i=j := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro i j; change i<j+1 ↔ _; omega

theorem indexZero (A : World) :
    ∀ ⦃i : A.N⦄, ¬A.pred lessIndex i A.raw.zero := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact Nat.not_lt_zero



#print axioms indexZero

end
end BLBMS.Numeric
