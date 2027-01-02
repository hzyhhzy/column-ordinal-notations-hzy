import Bound.EndpointLaws
/-! Cutting or hiding a part of the active history. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem readOk (A : World) :
    ∀ ⦃p q : A.N⦄, subread A p q → ok A p ∧ ok A q := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h => ⟨⟨h.1,h.2.2.left⟩,h.2.1,h.2.2.right⟩

theorem trimRead (A : World) :
    ∀ ⦃p e : A.N⦄, ok A p → live A p e → subread A p (trim A p e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h t => ⟨h.1,t.2.restrict h.2⟩

theorem readLive (A : World) :
    ∀ ⦃p q e : A.N⦄, subread A p q → live A q e → live A p e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ h t => ⟨t.1,h.2.2.live t.2⟩

theorem readOrder (A : World) :
    ∀ ⦃p q e u : A.N⦄, subread A p q → live A q e → live A q u →
      (precedes A p e u ↔ precedes A q e u) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h t v => h.2.2.order t.2 v.2

theorem readEarlier (A : World) :
    ∀ ⦃p q e u : A.N⦄, subread A p q → last A q u → live A p e → precedes A p e u → live A q e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h t v l => ⟨v.1,h.2.2.earlier t.2 v.2 l⟩

theorem readTrim (A : World) :
    ∀ ⦃p q e u : A.N⦄, subread A p q → last A q u → live A p e → precedes A p e u →
      trim A q e = trim A p e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h t v l => congrArg _ (h.2.2.project t.2 v.2 l)

theorem readRow (A : World) :
    ∀ ⦃p q e : A.N⦄, subread A p q → live A q e → row A p e = row A q e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ h t => h.2.2.same.key.base_eq (t.2.bound h.2.2.right)

theorem readSite (A : World) :
    ∀ ⦃p q i : A.N⦄, subread A p q → live A q (slotE A i) → siteOf A p i = siteOf A q i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ h t => h.2.2.same.key.site_eq t.2.2

theorem readHead (A : World) :
    ∀ ⦃p q i : A.N⦄, subread A p q → isHead A q i → isHead A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ h t => h.2.2.same.symm.key.head t.bound t

theorem readPointer (A : World) :
    ∀ ⦃p q i : A.N⦄, subread A p q → isHead A q i →
      ownerOf A p i = ownerOf A q i ∧ parentOf A p i = parentOf A q i ∧
      destOf A p i = destOf A q i ∧ (markedAt A p i ↔ markedAt A q i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p q i h t
  have s := h.2.2.same
  exact ⟨s.key.own t.bound,s.key.root t.bound,congrArg Cell.goal (s.eq t.bound),s.mark t.bound⟩

theorem readEnter (A : World) :
    ∀ ⦃p q i : A.N⦄, subread A p q → inside A q i → inside A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p q i h t
  have s := h.2.2
  have k := (s.same.key.within s.right.column.bound).mpr t
  rcases s.row with v|v
  · exact k.older v s.left.column.bound
  rw [v] at k
  exact k

theorem readHeads (A : World) :
    ∀ ⦃p q i k : A.N⦄, subread A p q → headsAt A q i k → headsAt A p i k := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h t => (h.2.2.same.key.mem (head_within t).bound).mpr t

theorem readStar (A : World) :
    ∀ ⦃p q x r y : A.N⦄, subread A p q → stars A q x r y → stars A p x r y := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ _ h t => h.2.2.same.clip.liftStar t

theorem readBlock (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → live A p (slotE A i) → isHead A p i →
      subread A p (block A p i) ∧ last A (block A p i) (slotE A i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i s h t
  have a := h.whole s.2 t
  exact ⟨⟨s.1,a.1⟩,a.2⟩

theorem previousRead (A : World) :
    ∀ ⦃p q e : A.N⦄, previous A p q e → subread A p q ∧ last A p e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ h => ⟨⟨h.1,h.2.1,h.2.2.2.toSubread⟩,h.2.2.1,h.2.2.2.last⟩

theorem previousLive (A : World) :
    ∀ ⦃p q u e : A.N⦄, previous A p q u → (live A q e ↔ live A p e ∧ precedes A p e u) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p q u e h
  rw [h.2.2.2.iff,and_assoc]

theorem hideRead (A : World) :
    ∀ ⦃p q i : A.N⦄, hidden A p q i → subread A p q ∧ last A q (slotE A i) ∧ word A q = word A p := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p q i h
  have t := h.2.2.read
  exact ⟨⟨h.1,h.2.1,t.1⟩,t.2,by rw [h.2.2.eq]⟩



#print axioms hideRead

end
end BLBMS.Numeric
