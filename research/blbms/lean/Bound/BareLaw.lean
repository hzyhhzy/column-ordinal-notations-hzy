import Bound.AuxSeries
/-! The last weld of an ordinary expansion has the canonical word of the actual child. -/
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

theorem onTipHead (A : World) :
    ∀ ⦃p x : A.N⦄, ok A p → headsAt A p (tip A p) x → live A p (slotE A x) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ s h => Frame.On.slot (.inr rfl) s.2 h

theorem readSelf (A : World) :
    ∀ ⦃p : A.N⦄, ok A p → subread A p p := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ s => ⟨s.1,s.1,s.2,s.2,⟨le_rfl,le_rfl,fun _ _ => rfl⟩,.inr rfl,fun k => ⟨.inr ⟨rfl,k⟩,s.2.final⟩⟩

theorem bareBefore (A : World) :
    ∀ ⦃p x : A.N⦄, ok A p → bare A p x →
      previous A p (priorTo A p x) (slotE A x) ∧
      tip A (priorTo A p x) = ownerOf A p x ∧ isHead A p x ∧
      ∀ k i, OlderStar A p x k i →
        headsAt A (priorTo A p x) (tip A (priorTo A p x)) k ∧
        stars A (priorTo A p x) k (parentOf A p x) i := by
  model_fact A
  simp only [OlderStar,std_graph,total_encode,true_and,and_true]
  intro p x s v
  have j := v.prev s.2
  have t := v.1.base_head s.2 v.2.1
  refine ⟨⟨s.1,j⟩,t.symm,v.2.1,?_⟩
  rintro k i ⟨m,w,u⟩
  rw [t] at m
  have z : k < ((total Frame p).beforeAt x).a.length := by
    rw [Frame.AtHead.prefix_len ⟨s.2,v.2.1,v.1⟩]
    exact w
  exact ⟨(j.same.key.mem z).mp m,j.same.ray s.2.form u z⟩

abbrev OrdinaryOut (A : World) (p x y : A.N) :=
  ∃ s, Series A (AuxCut A p x) (priorTo A p x) s ∧
    ∃ d q i, live A (priorTo A p x) (slotE A i) ∧
      fit A d (trim A (priorTo A p x) (slotE A i)) s q ∧ PivotRule A p x d ∧ y=word A q

theorem ordinaryLast {o : Ordinary} {b : Graph} {k : ℕ} (h : o.Base)
    (m : Complete (o.raw (k+1)) b) (u : Healthy b) :
    OrdinaryOut genuine (encode o.input) o.v (encode (canon b)) := by
  obtain ⟨G,d⟩ := h.raw_build m u
  obtain ⟨a,F,v,e⟩ := h.before_end d
  obtain ⟨i,q,t,r,J⟩ := h.end_trial d v e
  refine ⟨encode (o.aux k a F),?_,encode (Ticket.pack J),encode q,i,?_⟩
  · simp only [priorTo_std,total_encode]
    exact auxSeries h v
  simp only [PivotRule,OlderStar,std_graph,total_encode,true_and,and_true,
    Ordinary.input,Frame.beforeAt,h.own,h.par]
  refine ⟨t,Ticket.packed J,⟨Bool.false_ne_true,rfl,rfl,?_⟩,by rw [r]⟩
  intro i m s
  exact ⟨_,h.prefix_partner m s⟩

theorem bareEdge (A : World) :
    ∀ ⦃p x y : A.N⦄, ok A p → bare A p x → A.pred edgeIndex (word A p) y →
      (y=word A (priorTo A p x) ∨ A.pred edgeIndex (word A (priorTo A p x)) y) ∨
      OrdinaryOut A p x y := by
  model_fact A
  simp only [std_graph,Number.std_edge,total_encode,true_and,and_true]
  intro p x y s v e
  obtain ⟨b,w,rfl⟩ := (Number.edge_iff _ _).mp e
  rcases v.branch s.2 w with j|⟨o,h,l,rfl,k,c,t,u,rfl⟩
  · exact .inl (edgeFrom j)
  have R := (congrArg encode l).symm.trans s.1
  rw [←R]
  exact .inr (ordinaryLast h t u)

#print axioms bareBefore
#print axioms bareEdge

end
end BLBMS.Numeric
