import Compare.Current
import Compare.Charge
/-! For every newly charged physical head, carry its actual ray forward and the range of available queries backward. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


def Transit (a : Graph) (D : Stack) (t : Nat) (U : Column) (p : Nat) (H : Forest)
    (c : Nat) : Prop :=
  ∀ ⦃r⦄, r∈visible a t → height a r≤height a c →
    ∀ ⦃V q J F⦄, (D (height a r)).1=V++(q,J)::F →
    ∀ ⦃x⦄, x∈heads a t → lastIx a t U<x → x ≤ index a t U p H →
    Ray a x r (index a r V q J) true →
    ∃ y, y∈heads a c ∧ Ray a x c y true ∧ Ray a y r (index a r V q J) true ∧
      (Leads D (height a c) (height a r) (key (height a r) J) →
       Leads D p (height a r) (key (height a r) J))

theorem leads_self (D : Stack) (p : Nat) (α : WithTop Key) : Leads D p p α :=
  fun _ _ _ => .refl

namespace Current
variable {c : Nat} (C : Current a E D t U p H)
include C

theorem begin_at (v : Seen a t p c) : Transit a D t U p H c := by
  intro r h e V q J F _ x m _ l g
  obtain ⟨y,z,w,b⟩ := split_star C.ok.1.toCoherent C.col v (v:=⟨h,rfl⟩)
    (e.trans_eq v.2) m C.picked.mem l C.picked.addr g
  exact ⟨y,z,w,b,by rw [v.2];exact id⟩

theorem tally_step (v : r∈visible a t)
    (h : Way D (mass (height a t) (U++[(p,H)])) p (height a r))
    (b : Transit a D t U p H r)
    (z : (D (height a r)).1=V++(q,J)::F)
    (m : x∈heads a t) (l : x ≤ index a t U p H)
    (g : Ray a x r (index a r V q J) true)
    (a' : mass (height a r) V < mass (height a t) (U++[(p,H)])) :
    mass (height a r) (V++[(q,J)])≤mass (height a t) (U++[(p,H)]) ∧
      (x < index a t U p H → mass (height a r) (V++[(q,J)])<mass (height a t) (U++[(p,H)])) := by
  by_cases j : x≤lastIx a t U
  · have w := (C.old v h z m j g).trans_lt (mass_step (p:=p) (H:=H))
    exact ⟨w.le,fun _ => w⟩
  have d := not_le.mp j
  obtain ⟨_,_,_,_,u⟩ := b v le_rfl z m d l g
  have k := u (leads_self _ _ _)
  have y := C.active.replace C.legal C.ok (C.entry v z) z v (h.le_of C.safe C.test.1)
    m d l g k
  have w := add_bound (q:=q) a' y.1
  exact ⟨w.1,fun i => w.2 (y.2 i)⟩

theorem tally (v : r∈visible a t)
    (h : Way D (mass (height a t) (U++[(p,H)])) p (height a r))
    (b : Transit a D t U p H r)
    (z : (D (height a r)).1=V++(q,J)::F)
    (m : x∈heads a t) (l : x ≤ index a t U p H)
    (g : Ray a x r (index a r V q J) true) :
    mass (height a r) (V++[(q,J)])≤mass (height a t) (U++[(p,H)]) ∧
      (x < index a t U p H → mass (height a r) (V++[(q,J)])<mass (height a t) (U++[(p,H)])) := by
  induction V using List.reverseRecOn generalizing q J F x with
  | nil =>
    apply C.tally_step v h b z m l g
    exact (show mass (height a r) [] ≤ mass (height a t) U from
      le_of_not_gt (List.not_lt_nil _)).trans_lt mass_step
  | append_singleton G e ih =>
    rcases e with ⟨s,B⟩
    apply C.tally_step v h b z m l g
    obtain ⟨w,e',u',v'⟩ := C.partner v z m g
    rw [List.append_assoc,List.singleton_append] at z
    exact (ih z e' (u'.le.trans l) v').2 (u'.trans_le l)

theorem balance (v : r∈visible a t)
    (h : Way D (mass (height a t) (U++[(p,H)])) p (height a r))
    (b : Transit a D t U p H r) : Paid a D t (U++[(p,H)]) r := by
  intro V q J F z x m l g
  rw [lastIx_snoc] at l
  exact (C.tally v h b z m l g).1
end Current

end ScanRead
end BLBMS
