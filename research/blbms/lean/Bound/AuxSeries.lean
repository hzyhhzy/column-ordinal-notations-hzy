import Bound.Copies
import BLBMS.EarlierPartner
/-! Code successive completed auxiliary columns and their ray witnesses. -/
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

abbrev OlderStar (A : World) (p x k i : A.N) :=
  headsAt A p (ownerOf A p x) k ∧ A.pred lessIndex k x ∧ stars A p k (parentOf A p x) i

abbrev PivotRule (A : World) (p x d : A.N) :=
  ¬post A d ∧ source A d=parentOf A p x ∧ pivot A d=destOf A p x ∧
  ∀ i, headsAt A (priorTo A p x) (parentOf A p x) i →
    A.pred lessIndex i (leftCut A d) → ∃ k, OlderStar A p x k i

abbrev AuxCut (A : World) (p x s q : A.N) :=
  ∃ d, fit A d (priorTo A p x) s q ∧ PivotRule A p x d ∧
    ∀ k i, OlderStar A p x k i →
      live A (priorTo A p x) (slotE A k) ∧ stays A d (priorTo A p x) k ∧
      headsAt A q (tip A q) (send A d k) ∧ stars A q (send A d k) (parentOf A p x) i

theorem uniquePartner (A : World) :
    ∀ ⦃p x y r i : A.N⦄, ok A p → headsAt A p (tip A p) x → headsAt A p (tip A p) y →
      stars A p x r i → stars A p y r i → x=y := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  exact fun _ _ _ _ _ s m n f h => s.2.unique_ray m n f h

variable {o : Ordinary} {a b : Graph} {k : ℕ} {G : ℕ → ℕ}

theorem auxSeries (h : o.Base) (d : Built (o.pending k) b o.v G) :
    Series genuine (AuxCut genuine (encode o.input) o.v)
      (encode o.front) (encode (o.aux k b G)) := by
  induction k generalizing b G with
  | zero =>
    obtain ⟨w,u⟩ := h.origin d
    rw [Ordinary.aux,u,←w]
    exact series_zero _
  | succ k ih =>
    obtain ⟨a,F,v,w⟩ := h.earlier d
    have J := h.advance d v w
    apply series_more (ih v)
    refine ⟨encode (Ticket.pack J),?_⟩
    simp only [PivotRule,OlderStar,std_graph,total_encode,true_and,and_true,
      Ordinary.input,Frame.beforeAt,h.own,h.par]
    refine ⟨Ticket.packed J,⟨Bool.false_ne_true,rfl,rfl,?_⟩,?_⟩
    · intro i m u
      exact ⟨_,h.prefix_partner m u⟩
    rintro x i ⟨m,u,j⟩
    obtain ⟨B,C,_⟩ := h.oldPartner m u
    have t : x<o.front.a.length := B.2.2
    rw [Ticket.pack_send J t]
    refine ⟨B,.inr ?_,h.newPartner d v w m u,h.advance_star d m u j⟩
    change (Ticket.pack J).src o.front x
    unfold Ticket.src
    simp only [Ticket.pack,select_eq J.src.bound]
    exact C

#print axioms uniquePartner
#print axioms auxSeries

end
end BLBMS.Numeric
