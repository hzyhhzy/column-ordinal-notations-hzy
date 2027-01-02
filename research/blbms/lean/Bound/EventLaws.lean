import Bound.RayLaws
import BLBMS.ForwardRay
/-! Position of an active predecessor, the right witness, and their donors. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem partnerRight (A : World) :
    ∀ ⦃p i k : A.N⦄, ok A p → isHead A p i → headsAt A p (ownerOf A p i) k →
      ¬A.pred lessIndex i k → ∃ j, ray A p k (parentOf A p i) j ∧
        (j=destOf A p i ∨ precedes A p (slotE A j) (slotE A (destOf A p i))) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i k s h t n
  obtain ⟨j,b,w,v⟩ := s.2.valid.1.to_right h t (Nat.le_of_not_gt n)
  exact ⟨j,⟨b,w⟩,v⟩

theorem beforeHead (A : World) :
    ∀ ⦃p i e : A.N⦄, ok A p → isHead A p i → live A p e → precedes A p e (slotE A i) →
      precedes A p e (startE A (ownerOf A p i)) ∨ e=startE A (ownerOf A p i) ∨
        ∃ j, e=slotE A j ∧ headsAt A p (ownerOf A p i) j ∧ A.pred lessIndex j i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p i e s h u q
  rcases u.2.leftOf s.2 h q with v|v|⟨j,v,b,n⟩
  · exact .inl v
  · exact .inr (.inl (u.1.symm.trans (congrArg _ v)))
  exact .inr (.inr ⟨j,u.1.symm.trans (congrArg _ v),b,n⟩)

theorem beforeBridge (A : World) :
    ∀ ⦃p i j : A.N⦄, precedes A p (slotE A i) (slotE A j) →
      siteOf A p i=siteOf A p j ∨ precedes A p (slotE A i) (startE A (siteOf A p j)) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  rintro p i j (d|⟨h,_⟩)
  · exact .inr (.inl d)
  exact .inl h

theorem anchorRight (A : World) :
    ∀ ⦃p d n i w e : A.N⦄, ok A p → live A p (slotE A i) → isHead A p i →
      headsAt A p (ownerOf A p i) w → (∀ z, chosen A d p n z →
      headsAt A p (ownerOf A p i) z → A.pred lessIndex i z → ¬ A.pred lessIndex z w) →
      live A p e → chosen A d p n (vertex A e) → precedes A p (slotE A i) e →
      slotE A w=e ∨ precedes A p (slotE A w) e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true,chosen]
  intro p d n i w e s l h m v a k t
  have g := s.2.form
  have z := h.ownerCol g.scope
  have o := z.head m
  have u := o.site_eq.trans (owner_equal m)
  have q := (head_mem m).1
  rcases l.afterSlot s.2 h a.2 t with b|b|⟨j,b,r,y⟩
  · right; left
    have b := b.resolve_right (fun h => h.2.elim)
    change site (total Frame p).a i < (total Event e).base (total Frame p).a at b
    change site (total Frame p).a w < (total Event e).base (total Frame p).a
    rw [u,←h.site_eq]; exact b
  · right
    rw [b]
    exact .inr ⟨u.trans z.site_eq.symm,
      by change slotLt (site _ _) _ _; rw [u]; exact ⟨Nat.ne_of_gt q,.inl rfl⟩⟩
  rw [b] at k
  have b' := v j k r y
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt b') with rfl|d
  · exact .inl ((congrArg _ b.symm).trans a.1)
  right
  rw [b]
  exact .inr ⟨u.trans ((z.head r).site_eq.trans (owner_equal r)).symm,
    by change slotLt (site _ _) _ _; rw [u]; exact ⟨Nat.ne_of_gt q,.inr d⟩⟩

theorem beforeRow (A : World) :
    ∀ ⦃p e r : A.N⦄, precedes A p e (startE A r) ↔ A.pred lessIndex (row A p e) r := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p e r
  cases total Event e <;> simp [Event.lt,Event.inside,Event.base]



#print axioms beforeRow

end
end BLBMS.Numeric
