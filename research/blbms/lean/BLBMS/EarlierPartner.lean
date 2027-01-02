import BLBMS.BareEntry
/-! Unmarked expansion preserves the earlier heads. True ray endpoints determine their sources. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Frame.Ok.unique_ray (s : p.Ok) (m : x ∈ heads p.a p.tip) (u : y ∈ heads p.a p.tip)
    (h : Ray p.a x r i true) (d : Ray p.a y r i true) : x=y := by
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact (slotLt.irrefl r i ((s.valid.2.monotone ⟨s.column,.inr m⟩ ⟨s.column,.inr u⟩
      ⟨(Nat.ne_of_lt (head_mem m).1).symm,.inr l⟩ h d).2 rfl)).elim
  · exact l
  exact (slotLt.irrefl r i ((s.valid.2.monotone ⟨s.column,.inr u⟩ ⟨s.column,.inr m⟩
    ⟨(Nat.ne_of_lt (head_mem u).1).symm,.inr l⟩ d h).2 rfl)).elim

namespace Ordinary.Base
variable {o : Ordinary} {F G : Nat → Nat} (h : o.Base)
include h

theorem oldPartner (m : x∈heads o.a o.t) (w : x<o.v) :
    o.front.Live (.slot x) ∧ Shown o.proto o.q x ∧ x∈heads o.proto o.t := by
  have X := (h.prefix.key.mem w).mp m
  have K : o.front.Live (.slot x) := Frame.On.slot (.inr rfl) h.old_ok X
  exact ⟨K,⟨Nat.le_trans h.qt (Nat.le_of_lt (head_mem m).1),K.2.2,K.clear h.old_ok⟩,X⟩

theorem newPartner (d : Built (o.pending (k+1)) b o.v G) (v : Built (o.pending k) a o.v F)
    (e : Earlier a b F G (o.pending k).length) (m : x∈heads o.a o.t) (w : x<o.v) :
    (G ∘ o.shift (k+1)) x∈heads b (o.aux (k+1) b G).tip := by
  have T := h.advance d v e
  have y := (h.oldPartner m w).2
  have V := T.top.resolve_left (Nat.ne_of_lt h.rt).symm
  rw [T.apex]
  exact (T.mem V y.1).mpr y.2
end Ordinary.Base

#print axioms Frame.Ok.unique_ray
#print axioms Ordinary.Base.newPartner
end BLBMS
