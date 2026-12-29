import Bound.FrontLaws
/-! A concrete post ticket for each terminal star. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem frontBound (A : World) :
    ∀ ⦃d p s q x : A.N⦄, fit A d p s q →
      headsAt A p (source A d) x → A.pred lessIndex x (leftCut A d) →
      A.pred lessIndex (send A d x) (rightCut A d) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q x ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun k h => (a.prior k h).2.1

theorem donation (A : World) :
    ∀ ⦃p x : A.N⦄, ok A p → starEnd A p x →
      ∃ d, fit A d (block A p (pivot A d)) (stub A p x) (strip A p x) ∧ post A d ∧
        stars A p x (source A d) (pivot A d) ∧
        A.pred lessIndex (source A d) (ownerOf A p x) ∧
        tip A (stub A p x) = ownerOf A p x ∧ rightCut A d=x ∧
        live A (priorTo A p x) (slotE A (pivot A d)) ∧
        block A (priorTo A p x) (pivot A d)=block A p (pivot A d) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p x g w
  obtain ⟨r,l,D⟩ := w.donates g.2
  obtain ⟨F,H,_⟩ := D.post_trial
  refine ⟨encode (Ticket.pack H),?_⟩
  simp only [total_encode,true_and]
  have v := (visible_mem.mp D.earlier).1
  rw [← D.tgt] at v
  exact ⟨Ticket.packed H,rfl,D.chain,v,D.tgt.symm,rfl,D.past_in_prev.1,
    congrArg _ D.past_in_prev.2⟩



#print axioms donation

end
end BLBMS.Numeric
