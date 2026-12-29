import Bound.Vocabulary
import Bound.Chronology
/-! The label dependencies of active events have active endpoints. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

attribute [std_graph] OneY.PairPTO.ACA.standard_less

@[std_graph] theorem lt_std (i j : ℕ) : genuine.pred lessIndex i j ↔ i < j := by
  change OneY.PairPTO.ACA.standard lessIndex i j ↔ _
  rw [OneY.PairPTO.ACA.standard_less]

@[std_graph] theorem zero_std : genuine.raw.zero = (0 : ℕ) := rfl
@[std_graph] theorem succ_std (i : ℕ) : genuine.raw.S i = Nat.succ i := rfl

theorem slotRow (A : World) :
    ∀ ⦃p x : A.N⦄, row A p (slotE A x) = siteOf A p x := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intros; rfl

theorem startRow (A : World) :
    ∀ ⦃p x : A.N⦄, row A p (startE A x) = x := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intros; rfl

theorem on_iff (A : World) :
    ∀ ⦃p r : A.N⦄, live A p (startE A r) ↔ onRow A p r := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intros; rfl

theorem slotBefore (A : World) :
    ∀ ⦃p x : A.N⦄, precedes A p (startE A (siteOf A p x)) (slotE A x) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ => .inr ⟨rfl,trivial⟩

theorem lastRow (A : World) :
    ∀ ⦃p e : A.N⦄, ok A p → last A p e → row A p e = tip A p := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h m => m.2.base h.2

theorem liveBase (A : World) :
    ∀ ⦃p e : A.N⦄, live A p e → live A p (startE A (row A p e)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ m => m.2.row

theorem liveSite (A : World) :
    ∀ ⦃p i : A.N⦄, live A p (slotE A i) → live A p (startE A (siteOf A p i)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ m => Frame.Live.row m

theorem headSite (A : World) :
    ∀ ⦃p i : A.N⦄, isHead A p i → siteOf A p i = ownerOf A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h => h.site_eq

theorem atOwner (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → isHead A p i → headsAt A p (ownerOf A p i) i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h => h.at_owner s.2.form.scope

theorem liveBound (A : World) :
    ∀ ⦃p e : A.N⦄, ok A p → live A p e → A.pred lessIndex (vertex A e) (size A p) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h => h.2.bound s.2

theorem goalLive (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → live A p (slotE A i) → isHead A p i →
      live A p (slotE A (destOf A p i)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h u => h.goal s.2 u

theorem goalBefore (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → live A p (slotE A i) → isHead A p i →
      precedes A p (slotE A (destOf A p i)) (startE A (ownerOf A p i)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h u => h.goal_lt s.2 u

theorem goalSite (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → isHead A p i → siteOf A p (destOf A p i) = parentOf A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h => (s.2.form.link h).target.site_eq

theorem starsLive (A : World) :
    ∀ ⦃p i r j : A.N⦄, ok A p → live A p (slotE A i) → stars A p i r j → live A p (slotE A j) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ s h u => h.ray s.2 u

theorem friendLive (A : World) :
    ∀ ⦃p i k : A.N⦄, ok A p → live A p (slotE A i) → isHead A p i →
      headsAt A p (ownerOf A p i) k → live A p (slotE A k) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ s h u l => (h.own u).slot s.2 l

theorem slotInject (A : World) :
    ∀ ⦃i j : A.N⦄, slotE A i = slotE A j → i = j := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ h => Event.slot.inj (encode_injective h)

theorem noStart (A : World) :
    ∀ ⦃i j : A.N⦄, startE A i ≠ slotE A j := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro i j k; cases encode_injective k

theorem earlierRows (A : World) :
    ∀ ⦃p r t : A.N⦄, A.pred lessIndex r t → precedes A p (startE A r) (startE A t) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ h => .inl h

theorem starStart (A : World) :
    ∀ ⦃p i r j : A.N⦄, stars A p i r j → siteOf A p j = r := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ h => h.finish.site_eq

theorem splitEvent (A : World) :
    ∀ ⦃p e : A.N⦄, live A p e → e = startE A (vertex A e) ∨ e = slotE A (vertex A e) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p e h
  have u : ∀ w : Event, encode w = encode (Event.start w.atV) ∨
      encode w = encode (Event.slot w.atV) := by
    rintro (_|_) <;> simp [Event.atV]
  exact (u _).imp (h.1.symm.trans ·) (h.1.symm.trans ·)


#print axioms friendLive

end
end BLBMS.Numeric
