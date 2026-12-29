import Bound.Series
import BLBMS.BlankEntry
/-! A finite certificate of pre-cut steps for the actual completed repeated blocks. -/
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

abbrev RepeatCut (A : World) (p x s q : A.N) :=
  ∃ d, fit A d p s q ∧ ¬post A d ∧ pivot A d=x ∧
    ∀ e, live A p e → precedes A p e (slotE A x) → push A d e=e

theorem specialSeries {s : Special} {b : Graph} {k : ℕ} {G : ℕ → ℕ}
    (h : s.Ready) (g : Sound s.a) (d : Built (s.copies (k+1)) b s.v G) :
    Series genuine (RepeatCut genuine (encode s.parcel) s.e)
      (encode s.parcel) (encode (s.many b)) := by
  induction k generalizing b G with
  | zero =>
    rw [←h.origin d]
    exact series_zero _
  | succ k ih =>
    obtain ⟨a,F,v,w⟩ := h.earlier d
    have J := h.trial g d v w
    apply series_more (ih v)
    refine ⟨encode (Ticket.pack J),?_⟩
    simp only [std_graph,total_encode,true_and,and_true]
    refine ⟨Ticket.packed J,Bool.false_ne_true,rfl,?_⟩
    intro e l t
    have f := (J.front l.2 t).2.1
    have y := Ticket.pack_send J (l.2.bound J.start)
    rw [h.keep d f] at y
    refine (congrArg encode ?_).trans l.1
    unfold Ticket.push
    generalize total Event e=u at y ⊢
    cases u <;> simp only [Event.atV] at y <;> simp only [Event.push,y]

theorem edgeFrom {a b : Graph} (v : b=canon a ∨ Move b (canon a)) :
    encode b=encode (canon a) ∨ edge (encode (canon a)) (encode b) :=
  v.imp (congrArg encode) fun m => (Number.edge_iff _ _).mpr ⟨b,m,rfl⟩

theorem emptyStop {y : ℕ} : ¬edge (encode ([] : Graph)) y := by
  intro e
  obtain ⟨b,(⟨n,u⟩|⟨_,l⟩),_⟩ := (Number.edge_iff _ _).mp e
  · exact u.1.1 rfl
  exact Nat.not_lt_zero _ l

#print axioms specialSeries
#print axioms emptyStop

end
end BLBMS.Numeric
