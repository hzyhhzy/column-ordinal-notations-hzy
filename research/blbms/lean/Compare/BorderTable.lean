import Compare.Subpair
/-! Physical slots already paired when two heights are opened. The partner of an old head may be a star at a new owner. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}


structure Rows (a b : Graph) (K : Nat → Prop) (f : Nat → Nat) : Prop where
  left : Healthy a
  right : Healthy b
  strict : ∀ ⦃x y⦄, K x → K y → x < y → f x < f y
  col : ∀ ⦃x⦄, K x → IsCol a x → IsCol b (f x)
  head : ∀ ⦃x⦄, K x → IsHead a x → IsHead b (f x)
  atCol : ∀ ⦃x⦄, K x → IsHead a x → K (owner a x) ∧ owner b (f x)=f (owner a x)

structure BorderTable (a b : Graph) (h k : Nat) (K : Nat → Prop) (f : Nat → Nat)
    : Prop extends Rows a b K f where
  last : K h
  point : f h=k
  endAt : ∀ ⦃x⦄, K x → x ≤ h
  down : ∀ ⦃x y r⦄, K y → Slot a r y → x ∈ heads a r → x≤h → slotLt r x y → K x
  follow : ∀ ⦃x r y⦄, K x → IsHead a x → past a x≤h → Ray a x r y true →
    K y ∧ Ray b (f x) (f r) (f y) true
  previous : ∀ ⦃x⦄, K x → IsHead a x → past a x≤h → Iso a x b (f x) (TaggedBy K f)

namespace Rows
variable (T : Rows a b K f)
include T

theorem le (u : K x) (v : K y) (w : x≤y) : f x≤f y := by
  rcases Nat.eq_or_lt_of_le w with rfl|p
  · exact Nat.le_refl _
  exact Nat.le_of_lt (T.strict u v p)

theorem lt (u : K x) (v : K y) : f x<f y ↔ x<y :=
  ⟨fun w => Nat.lt_of_not_ge fun t => Nat.not_lt_of_ge (T.le v u t) w,T.strict u v⟩

theorem mem (u : K x) (c : IsCol a r) (t : x ∈ heads a r) : f x ∈ heads b (f r) := by
  have e := c.head t
  have H := (T.head u e).at_owner T.right.1.scope
  rwa [(T.atCol u e).2, owner_equal t] at H

theorem slot (u : K x) (t : Slot a r x) : K r ∧ Slot b (f r) (f x) := by
  rcases t.position with rfl|v
  · exact ⟨u,(T.col u t.col).slot⟩
  have R := (T.atCol u (t.col.head v)).1
  rw [owner_equal v] at R
  exact ⟨R,T.col R t.col,.inr (T.mem u t.col v)⟩

theorem order (u : K x) (v : K y) (U : Slot a r x) (_V : Slot a r y)
    (l : slotLt r x y) : slotLt (f r) (f x) (f y) := by
  have A := (T.slot u U).1
  have D := (head_mem (U.position.resolve_left l.1)).1
  exact ⟨Nat.ne_of_gt (T.strict A u D),l.2.imp (congrArg f) (T.strict u v)⟩

end Rows

structure Bundle (a b : Graph) (h k : Nat) (K : Nat → Prop) (f : Nat → Nat) : Prop
    extends BorderTable a b h k K f where
  block : Iso a h b k (TaggedBy K f)

end BLBMS
