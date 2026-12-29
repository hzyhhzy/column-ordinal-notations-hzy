import Bound.BareEnds
/-! Location of the terminal head and of events that a change of its value must leave fixed. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem headEarlier (A : World) :
    ∀ ⦃p i k : A.N⦄, ok A p → isHead A p i → headsAt A p (ownerOf A p i) k →
      A.pred lessIndex k i → precedes A p (slotE A k) (slotE A i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i k s u v h
  have L := (u.ownerCol s.2.form.scope)
  have e := (show Slot (total Frame p).a (owner (total Frame p).a i) k from
    ⟨L,.inr v⟩).site_eq
  exact .inr ⟨e.trans u.site_eq.symm,fun t => (Nat.ne_of_gt (head_mem v).1) (t.trans e),.inr h⟩

theorem headTerminal (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → last A p (slotE A i) → ¬inside A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s k => k.no_entry s.2

theorem pushStart (A : World) :
    ∀ ⦃d i : A.N⦄, push A d (startE A i) = startE A (send A d i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intros; rfl

theorem pushSlot (A : World) :
    ∀ ⦃d i : A.N⦄, push A d (slotE A i) = slotE A (send A d i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intros; rfl

theorem startVertex (A : World) :
    ∀ ⦃i : A.N⦄, vertex A (startE A i) = i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intros; rfl

theorem slotVertex (A : World) :
    ∀ ⦃i : A.N⦄, vertex A (slotE A i) = i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intros; rfl

theorem tipMatches (A : World) :
    ∀ ⦃d p s q : A.N⦄, fit A d p s q →
      stays A d p (tip A p) ∧ tip A q=send A d (tip A p) ∧ (shut A p ↔ shut A q) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q  ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact ⟨a.tip_stays,a.apex,by rw [a.lid]⟩

theorem tipHead (A : World) :
    ∀ ⦃d p s q i : A.N⦄, fit A d p s q →
      last A p (slotE A i) → isHead A p i →
      isHead A q (send A d i) ∧ (markedAt A p i ↔ markedAt A q (send A d i)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q i ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  intro h v
  have k := (a.tail_last h).resolve_left
    (fun t => v.not_col ((Event.slot.inj t).symm ▸ a.left.col))
  exact ⟨a.head k v,not_iff_not.mp (a.clear_iff k)⟩

theorem rowMatches (A : World) :
    ∀ ⦃d p s q e : A.N⦄, fit A d p s q →
      stays A d p (vertex A e) → live A p e →
      stays A d p (row A p e) ∧ row A q (push A d e) = send A d (row A p e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro d p s q e ⟨hp,hs,hq,a⟩
  unfold Ticket.fit at a
  exact fun v k => a.row_of v k.2



#print axioms rowMatches

end
end BLBMS.Numeric
