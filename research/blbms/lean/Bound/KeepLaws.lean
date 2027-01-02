import Bound.PartHeads
/-! Restriction of the retained part of a ticket. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem takeStays (A : World) :
    ∀ ⦃d p x : A.N⦄, takes A d p x → stays A d p x := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ h => Or.inr h

theorem hideStays (A : World) :
    ∀ ⦃d p q i x : A.N⦄, hidden A p q i → (stays A d p x ↔ stays A d q x) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro d p q i x h
  unfold Ticket.kept Ticket.src
  rw [h.2.2.eq]



#print axioms hideStays

end
end BLBMS.Numeric
