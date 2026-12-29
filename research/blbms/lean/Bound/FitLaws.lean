import Bound.ReadLaws
/-! Reusing a matching certificate in arithmetic. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem fitOk (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      ok A p ∧ ok A s ∧ ok A q := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact ⟨⟨hp,a.start⟩,⟨hs,a.feed.valid⟩,hq,a.finish⟩

theorem fitRead (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      subread A q s := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact ⟨hq,hs,a.supply⟩

theorem fitCut (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      live A p (slotE A (pivot A d)) ∧ siteOf A p (pivot A d) = source A d := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact ⟨a.cut_live,(a.pivot.slot a.left.col).site_eq⟩

theorem fitTip (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      tip A s = target A d ∧ send A d (source A d) = target A d := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact ⟨a.feed.apex,a.root⟩

theorem fitPost (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      post A d → bare A s (rightCut A d) ∧ send A d (pivot A d) = rightCut A d := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro k
  exact ⟨a.post_bare k,by rw [a.post_cut k]; exact (a.post k).2.2.2.2.2.1⟩

theorem fitPivot (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      oldTail A d p (slotE A (pivot A d)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact a.pivot_tail

theorem fitLast (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      last A p e → oldTail A d p e ∧ last A q (push A d e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun k => ⟨a.tail_last k.2,a.end_match k.2⟩

theorem fitBare (A : World) :
    ∀ ⦃d p s q i : A.N⦄, fit A d p s q →
      bare A p i → bare A q (send A d i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q i ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact a.bare

theorem fitTail (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      oldTail A d p e → stays A d p (vertex A e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro k
  rcases k with k|k
  · unfold Ticket.kept Stayed
    rw [k]; exact .inl ⟨.inr (.inl rfl),a.left.beginLt⟩
  exact .inr k

theorem fitLive (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      stays A d p (vertex A e) → live A p e → live A q (push A d e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun j k => a.live j k.2

theorem fitForward (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      oldTail A d p e → live A p e → newTail A d q (push A d e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun j _ => a.new_tail j

theorem fitOrder (A : World) :
    ∀ ⦃d p s q e u : A.N⦄, fit A d p s q →
      stays A d p (vertex A e) → stays A d p (vertex A u) →
      live A p e → live A p u →
      (precedes A q (push A d e) (push A d u) ↔ precedes A p e u) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e u ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun j k w v => a.before_iff j k w.2 v.2

theorem fitReverse (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      newTail A d q e → live A q e →
      ∃ u, oldTail A d p u ∧ live A p u ∧ push A d u = e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro t m
  obtain ⟨u,v,w,j⟩ := a.old_tail t m.2
  refine ⟨encode u,?_⟩
  simp only [total_encode,true_and]
  exact ⟨v,w,(congrArg _ j).trans m.1⟩

theorem fitChunk (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      oldTail A d p e → live A p e → fit A d (trim A p e) s (trim A q (push A d e)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro t m
  exact ⟨hs,Ticket.chunk a t m.2⟩

theorem fitExpand (A : World) :
    ∀ ⦃d p s q w i : A.N⦄, fit A d p s q →
      hidden A w p i → ∃ u, hidden A u q (send A d i) ∧ fit A d w s u := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q w i ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  rintro ⟨j,_,h⟩
  obtain ⟨v,l,r⟩ := Ticket.expand a h
  refine ⟨encode v,?_⟩
  simp only [total_encode,true_and]
  exact ⟨⟨hq,l⟩,j,hs,r⟩



#print axioms fitExpand

end
end BLBMS.Numeric
