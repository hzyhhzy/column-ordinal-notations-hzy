import Bound.ChangeLaws
import BLBMS.Guide
/-! Vertex thresholds. A missing event is always an unentered star before a chosen anchor. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

abbrev chosen (A : World) (d p n i : A.N) :=
  A.pred lessIndex i (rightCut A d) ∨ gets A d p i ∨ A.pred lessIndex i n

theorem atZero (A : World) :
    ∀ ⦃d p i : A.N⦄, chosen A d p A.raw.zero i ↔ A.pred lessIndex i (rightCut A d) ∨ gets A d p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  intro d p i
  change (_ ∨ _ ∨ i<0) ↔ _
  simp

theorem atSucc (A : World) :
    ∀ ⦃d p n i : A.N⦄, chosen A d p (A.raw.S n) i ↔ chosen A d p n i ∨ i=n := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  intro d p n i
  change (_ ∨ _ ∨ i<n+1) ↔ _
  simp only [Nat.lt_succ_iff,Nat.le_iff_lt_or_eq,or_assoc]

theorem atSize (A : World) :
    ∀ ⦃d p e : A.N⦄, ok A p → live A p e → chosen A d p (size A p) (vertex A e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  exact fun _ _ _ s l => .inr (.inr (l.2.bound s.2))

theorem chooseBase (A : World) :
    ∀ ⦃d p s q n i : A.N⦄, fit A d p s q →
      live A q (startE A i) → chosen A d q n i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q n i ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro l
  rcases Nat.lt_or_ge i (total Ticket d).m with h|h
  · exact .inl h
  exact .inr (.inl (a.dst.column h (l.clear a.finish) (l.col a.finish)))

theorem chooseEnd (A : World) :
    ∀ ⦃d p s q n e : A.N⦄, fit A d p s q →
      last A q e → chosen A d q n (vertex A e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q n e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro l
  obtain ⟨u,h⟩ := a.start.last
  rw [l.2.unique a.finish (a.end_match h) |>.symm]
  rcases a.new_tail (a.tail_last h) with e|k
  · rw [e]; exact .inl a.right.beginLt
  exact .inr (.inl k)

theorem omitted (A : World) :
    ∀ ⦃d p s q n i : A.N⦄, fit A d p s q →
      live A q (slotE A i) → ¬chosen A d q n i →
      isHead A q i ∧ markedAt A q i ∧ gap A q i ∧ ¬inside A q i ∧
      ∃ y, chosen A d q n y ∧ headsAt A q (ownerOf A q i) y ∧
        A.pred lessIndex i y ∧ parentOf A q y = parentOf A q i ∧
        ∀ z, chosen A d q n z → headsAt A q (ownerOf A q i) z →
          A.pred lessIndex i z → ¬A.pred lessIndex z y := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  rintro d p s q n i ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro m w
  have l := Nat.le_of_not_gt (fun h => w (.inl h))
  obtain ⟨h,k,f,y,t,j,g,e,c⟩ := a.dst.guide
    (L:=fun x => x < (total Ticket d).m ∨
      (total Ticket d).dst (total Frame q) x ∨ x < n)
    (fun _ h => .inr (.inl h)) l m.2.2 (m.clear a.finish) w
  exact ⟨h,k,f,fun v => a.finish.clear _ v k,y,t,j,g,e,
    fun z u b v => Nat.not_lt_of_ge (c z u b v)⟩



#print axioms omitted

end
end BLBMS.Numeric
