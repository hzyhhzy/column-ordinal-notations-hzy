import Bound.Parts
import BLBMS.Rear
/-! Pull pointers, starred partners and entrances for a retained head back to the correct input. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem readBackHead (A : World) :
    ∀ ⦃p s i : A.N⦄, subread A p s → live A s (slotE A i) → isHead A p i → isHead A s i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ v u h => v.2.2.same.key.head u.2.2 h

theorem readBackPartner (A : World) :
    ∀ ⦃p s i j r y : A.N⦄, subread A p s → live A s (slotE A i) →
      headsAt A p (ownerOf A p i) j → A.pred lessIndex j i → stars A p j r y →
      headsAt A s (ownerOf A s i) j ∧ stars A s j r y := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p s i j r y v u h t m
  have k := v.2.2
  have l := Nat.lt_trans t u.2.2
  rw [k.same.key.own u.2.2] at h
  exact ⟨(k.same.key.mem l).mp h,k.same.ray k.left.form m l⟩

theorem tailFrom (A : World) :
    ∀ ⦃d p s q i : A.N⦄, fit A d p s q →
      newTail A d q (slotE A i) → live A q (slotE A i) → isHead A q i →
      ¬live A s (slotE A i) → ∃ x, takes A d p x ∧ send A d x=i ∧
        live A p (slotE A x) ∧ isHead A p x ∧ ¬(post A d ∧ x=leftCut A d) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q i ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact a.rear

theorem partBefore (A : World) :
    ∀ ⦃d p s q e u : A.N⦄, fit A d p s q →
      live A s e → live A q u → precedes A q u e → live A s u := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e u ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun k v p => ⟨v.1,a.feed_prev k.2 v.2 p⟩

theorem tailHead (A : World) :
    ∀ ⦃d p s q x : A.N⦄, fit A d p s q →
      takes A d p x → isHead A p x → ¬(post A d ∧ x=leftCut A d) →
      stays A d p (ownerOf A p x) ∧ ownerOf A q (send A d x)=send A d (ownerOf A p x) ∧
      stays A d p (parentOf A p x) ∧ send A d (parentOf A p x)=parentOf A q (send A d x) ∧
      stays A d p (destOf A p x) ∧ send A d (destOf A p x)=destOf A q (send A d x) ∧
      (markedAt A p x ↔ markedAt A q (send A d x)) ∧
      (inside A q (send A d x) ↔ inside A p x) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q x ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro k h n
  obtain ⟨v,t⟩ := a.owner_follows k h
  obtain ⟨m,j⟩ := a.goal_pair k h n
  obtain ⟨w,e⟩ := a.goal k h n
  exact ⟨v,t,m,j,w,e,not_iff_not.mp (a.clear_iff k),a.enter k⟩

theorem tailPartner (A : World) :
    ∀ ⦃d p s q x k y : A.N⦄, fit A d p s q →
      takes A d p x → isHead A p x → ¬(post A d ∧ x=leftCut A d) →
      headsAt A q (ownerOf A q (send A d x)) k → A.pred lessIndex k (send A d x) →
      chosen A d q A.raw.zero k → stars A q k (parentOf A q (send A d x)) y →
      ∃ i j, stays A d p i ∧ headsAt A p (ownerOf A p x) i ∧ A.pred lessIndex i x ∧
      send A d i=k ∧ stars A p i (parentOf A p x) j ∧ stays A d p j ∧ send A d j=y := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q x k y ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro v h n j l b m
  exact a.partner v h n j l (b.imp_right (fun t => t.resolve_right (Nat.not_lt_zero _))) m



#print axioms tailPartner

end
end BLBMS.Numeric
