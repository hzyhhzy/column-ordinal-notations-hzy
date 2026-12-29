import Bound.StarPaths
import BLBMS.Overlap
/-! Partition the initially retained events, including the unique possible overlap of the supplied prefix and tail. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem partFeed (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A s e → chosen A d q A.raw.zero (vertex A e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun h => (a.fed_kept h.2).imp_right Or.inl

theorem partPush (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A p e → stays A d p (vertex A e) → chosen A d q A.raw.zero (vertex A (push A d e)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun h m => (a.carried h.2 m).imp_right Or.inl

theorem partTail (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A q e → chosen A d q A.raw.zero (vertex A e) →
      live A s e ∨ newTail A d q e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro u k
  have v := k.imp_right (fun h => h.resolve_right (Nat.not_lt_zero _))
  exact (a.partition u.2 v).imp_left (fun m => ⟨u.1,m⟩)

theorem partOrder (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A p e → oldTail A d p e →
      e=slotE A (pivot A d) ∨ precedes A p (slotE A (pivot A d)) e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro u h
  exact (a.tail_order h u.2).imp_left (fun m => u.1.symm.trans (congrArg _ m))

theorem partEarlier (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A p e → precedes A p e (slotE A (pivot A d)) →
      stays A d p (vertex A e) ∧ live A s (push A d e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun v k => ⟨(a.front v.2 k).1,a.pushed_front v.2 k⟩

theorem partOverlap (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A p e → stays A d p (vertex A e) → live A s (push A d e) →
      precedes A p e (slotE A (pivot A d)) ∨ post A d ∧ e=slotE A (pivot A d) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro u k w
  exact (a.overlap u.2 k w).imp_right fun ⟨b,h⟩ => ⟨b,u.1.symm.trans (congrArg _ h)⟩

theorem partCarry (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      live A p e → stays A d p (vertex A e) →
      oldTail A d p e ∨ live A s (push A d e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro u k
  exact or_iff_not_imp_left.mpr (a.from_front u.2 k)

theorem partEnter (A : World) :
    ∀ ⦃d p s q i : A.N⦄, fit A d p s q →
      live A s (slotE A i) → isHead A q i → inside A q i →
      inside A s i ∨ post A d ∧ i=rightCut A d ∧ inside A p (pivot A d) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q i ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact a.enter_prefix

theorem partPost (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      post A d → isHead A p (pivot A d) ∧ headsAt A p (source A d) (pivot A d) ∧
      pivot A d = leftCut A d := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro g
  rw [a.post_cut g]; exact ⟨(a.post g).1,(a.post g).2.1,rfl⟩



#print axioms partPost

end
end BLBMS.Numeric
