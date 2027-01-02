import Bound.Copies
/-! Classify every edge of a blank reading by arithmetic certificates. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

open BLBMS.Number (edge edgeIndex initIndex initial)

theorem blankEdge (A : World) :
    ∀ ⦃p y : A.N⦄, ok A p → emptyEnd A p → A.pred edgeIndex (word A p) y →
    (∀ j, ¬A.pred edgeIndex y j) ∨
    ∃ q, previous A p q (startE A (tip A p)) ∧
      ((y=word A q ∨ A.pred edgeIndex (word A q) y) ∨
        ∃ x, inside A p x ∧ live A q (slotE A x) ∧ isHead A q x ∧ ¬markedAt A q x ∧
          ∃ u, Series A (RepeatCut A (block A q x) x) (block A q x) u ∧ y=word A u) := by
  model_fact A
  simp only [std_graph,Number.std_edge,total_encode,true_and,and_true]
  intro p y g m v
  obtain ⟨b,o,rfl⟩ := (Number.edge_iff _ _).mp v
  rcases m.branch g.2 o with k|⟨s,i,c,d,w,rfl⟩
  · rcases m.cut_back g.2 k with rfl|⟨q,h,t⟩
    · exact .inl fun _ => emptyStop
    refine .inr ⟨encode q,?_⟩
    simp only [total_encode,true_and]
    exact ⟨⟨g.1,h⟩,.inl (edgeFrom t)⟩
  obtain ⟨q,h,e,l,x,t,j⟩ := m.outer g.2 s
  obtain ⟨G,Z⟩ := s.build d w
  refine .inr ⟨encode q,?_⟩
  simp only [total_encode,true_and]
  refine ⟨⟨g.1,h⟩,.inr ⟨_,e,l,x,t,encode ((specialData (total Frame p).a).many c),?_,?_⟩⟩
  · rw [j]; exact specialSeries s g.2.valid.1 Z
  rw [total_encode]; rfl

#print axioms blankEdge

end
end BLBMS.Numeric
