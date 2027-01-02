import Bound.StubLaws
import BLBMS.FrontData
/-! Geometry for computing the action on interface constraints. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem frontSame (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A p e → precedes A p e (startE A (source A d)) → push A d e=e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro v h
  exact (congrArg _ (a.early_push v.2 h)).trans v.1

theorem frontSplit (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A p e → precedes A p e (slotE A (pivot A d)) →
      precedes A p e (startE A (source A d)) ∨ e=startE A (source A d) ∨
      ∃ x, e=slotE A x ∧ headsAt A p (source A d) x ∧ A.pred lessIndex x (leftCut A d) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro v h
  rcases a.classify v.2 h with m|m|⟨x,g,b,i⟩
  · exact .inl m
  · exact .inr (.inl (v.1.symm.trans (congrArg _ m)))
  exact .inr (.inr ⟨_,v.1.symm.trans (congrArg _ g),b,i⟩)

theorem frontPair (A : World) :
    ∀ ⦃d p s q x : A.N⦄, fit A d p s q →
      headsAt A p (source A d) x → A.pred lessIndex x (leftCut A d) →
      headsAt A s (tip A s) (send A d x) ∧ stars A s (send A d x) (source A d) x := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q x ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact a.prior_head



#print axioms frontPair

end
end BLBMS.Numeric
