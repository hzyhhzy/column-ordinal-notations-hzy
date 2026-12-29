import Bound.KeepLaws
/-! Chronological predecessors, whole blocks and support on a shorter reading. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem wholeBlock (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → live A p (slotE A i) → isHead A p i →
      hidden A p (block A p i) i ∨ block A p i=trim A p (slotE A i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i s l h
  by_cases k : (total Frame p).Enter i
  · exact .inl ⟨s.1,s.2,h,k,rfl⟩
  exact .inr (congrArg _ (l.block_eq h k))

theorem priorTrim (A : World) :
    ∀ ⦃p q e u : A.N⦄, previous A p q e → last A q u → trim A p u=q := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p q e u h l
  exact (congrArg _ (h.2.2.2.equal l.2)).trans h.2.1

theorem priorHead (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → last A p (slotE A i) → isHead A p i →
      previous A p (priorTo A p i) (slotE A i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i h l m
  exact ⟨h.1,(show (total Frame p).AtHead i from ⟨h.2,m,l⟩).prev⟩

theorem priorClose (A : World) :
    ∀ ⦃p : A.N⦄, ok A p → shut A p →
      ∃ q, previous A p q (slotE A (tip A p)) ∧ word A q=word A p := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p h s
  refine ⟨encode (total Frame p).reopen,?_⟩
  simp only [total_encode,true_and]
  exact ⟨⟨h.1,h.2.closed s⟩,rfl⟩

theorem readStays (A : World) :
    ∀ ⦃d p q e : A.N⦄, subread A p q → live A q e → stays A d q (vertex A e) → stays A d p (vertex A e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro d p q e h l
  have z := h.2.2.same
  have j := l.2.bound h.2.2.right
  unfold Ticket.kept Ticket.src Stayed Port keys
  rw [z.key.mem j]
  exact Or.imp_right fun ⟨m,s⟩ => ⟨m,Nat.lt_of_lt_of_le s z.left⟩

theorem starEndData (A : World) :
    ∀ ⦃p i : A.N⦄, starEnd A p i ↔ last A p (slotE A i) ∧ isHead A p i ∧ markedAt A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ => Iff.rfl

theorem emptyData (A : World) :
    ∀ ⦃p : A.N⦄, emptyEnd A p ↔ last A p (startE A (tip A p)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ => Iff.rfl



#print axioms emptyData

end
end BLBMS.Numeric
