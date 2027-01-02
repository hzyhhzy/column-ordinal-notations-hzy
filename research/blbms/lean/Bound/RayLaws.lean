import Bound.Chosen
import BLBMS.RayReach
/-! The geometric identities for pulling a partner across several columns. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem rayDown (A : World) :
    ∀ ⦃p i r j : A.N⦄, ok A p → isHead A p i → ray A p i r j → A.pred lessIndex r (ownerOf A p i) →
      r ≠ parentOf A p i → A.pred lessIndex r (parentOf A p i) ∧
      isHead A p (destOf A p i) ∧ ownerOf A p (destOf A p i) = parentOf A p i ∧
      ray A p (destOf A p i) r j ∧ (stars A p i r j → markedAt A p i ∧ stars A p (destOf A p i) r j) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro p i r j s h ⟨b,g⟩ l k
  have a := g.remote s.2.form h l k
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,fun v => (v.remote s.2.form h l k).2.2.2.2 rfl⟩

theorem throughDonor (A : World) :
    ∀ ⦃p i r j k y : A.N⦄, ok A p → isHead A p i → ray A p i r j → A.pred lessIndex r (ownerOf A p i) →
      r ≠ parentOf A p i → headsAt A p (ownerOf A p i) k → A.pred lessIndex k i →
      stars A p k r y → ∃ u, stars A p k (parentOf A p i) u ∧
      headsAt A p (parentOf A p i) u ∧ A.pred lessIndex u (destOf A p i) ∧ stars A p u r y := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro p i r j k y s h ⟨_,g⟩
  exact s.2.valid.1.intermediate h g

theorem partnerBefore (A : World) :
    ∀ ⦃p i k y : A.N⦄, ok A p → isHead A p i → headsAt A p (ownerOf A p i) k →
      A.pred lessIndex k i → stars A p k (parentOf A p i) y →
      precedes A p (slotE A y) (slotE A (destOf A p i)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ s => s.2.valid.1.partner_before

theorem priorStar (A : World) :
    ∀ ⦃p i k : A.N⦄, ok A p → isHead A p i → gap A p i → headsAt A p (ownerOf A p i) k →
      A.pred lessIndex k i → ∃ j u, headsAt A p (ownerOf A p i) j ∧ A.pred lessIndex j i ∧
      (k=j ∨ A.pred lessIndex k j) ∧ stars A p j (parentOf A p i) u := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i k s h g m q
  obtain ⟨j,u,r,f,k,e⟩ := s.2.valid.1.previous_star h g m q
  exact ⟨j,u,r,f,Nat.eq_or_lt_of_le k,e⟩

theorem rayParent (A : World) :
    ∀ ⦃p i j : A.N⦄, ok A p → isHead A p i → ray A p i (parentOf A p i) j →
      j=destOf A p i ∧ (stars A p i (parentOf A p i) j → markedAt A p i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro p i j s h ⟨_,v⟩
  have k := Ray.direct s.2.form h
  exact ⟨(v.unique s.2.form k).1,fun w => (k.unique s.2.form w).2⟩

theorem directStar (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → isHead A p i → markedAt A p i →
      stars A p i (parentOf A p i) (destOf A p i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i s h m
  exact Ray.hop_star h m (.stop (s.2.form.link h).target)

theorem parentLess (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → isHead A p i → A.pred lessIndex (parentOf A p i) (ownerOf A p i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h => h.parent_lt s.2.form.scope

theorem goalLess (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → isHead A p i → A.pred lessIndex (destOf A p i) (ownerOf A p i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h => (s.2.form.link h).pastTarget

theorem ownerLess (A : World) :
    ∀ ⦃p i : A.N⦄, ok A p → isHead A p i → A.pred lessIndex (ownerOf A p i) i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h => (h.attached s.2.form.scope).1

theorem friendData (A : World) :
    ∀ ⦃p i k : A.N⦄, ok A p → isHead A p i → headsAt A p (ownerOf A p i) k →
      isHead A p k ∧ ownerOf A p k = ownerOf A p i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ s h u => ⟨(h.ownerCol s.2.form.scope).head u,owner_equal u⟩

theorem rayLive (A : World) :
    ∀ ⦃p i r j : A.N⦄, ok A p → live A p (slotE A i) → ray A p i r j → live A p (slotE A j) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ s l ⟨_,u⟩ => l.ray s.2 u

theorem raySite (A : World) :
    ∀ ⦃p i r j : A.N⦄, ray A p i r j → siteOf A p j = r := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ ⟨_,u⟩ => u.finish.site_eq



#print axioms raySite

end
end BLBMS.Numeric
