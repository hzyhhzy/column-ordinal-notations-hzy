import Bound.EarlierLaws
import BLBMS.FeedTrim
/-! Chronological truncation at the end of a pre-supply. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem trimFeed (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q → ¬post A d → last A s e → trim A q e=s := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩ k h
  unfold Ticket.fit at a
  exact (congrArg _ (a.feed_trim k h.2)).trans hs



#print axioms trimFeed

end
end BLBMS.Numeric
