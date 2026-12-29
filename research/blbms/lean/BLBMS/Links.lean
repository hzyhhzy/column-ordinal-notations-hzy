import BLBMS.Geometry

/-! In a fixed column r its end is named by r, and is last.
For a head x, slot membership uses the actual *vertex*, not the
parent's numerical address, which can be reused in different branches. -/
namespace BLBMS
set_option autoImplicit false

def dest (a : Graph) (x : Nat) := (cell a x).goal
def marked (a : Graph) (x : Nat) := (cell a x).star = true
def site (a : Graph) (x : Nat) :=
  if (cell a x).column then x else owner a x
def slotLt (r x y : Nat) : Prop := x ≠ r ∧ (y = r ∨ x < y)
def slotLe (r x y : Nat) : Prop := x = y ∨ slotLt r x y

structure Slot (a : Graph) (r x : Nat) : Prop where
  col : IsCol a r
  position : x = r ∨ x ∈ heads a r

structure Link (a : Graph) (x : Nat) : Prop where
  target : Slot a (parent a x) (dest a x)
  pastTarget : dest a x < owner a x
  closed : dest a x = parent a x → past a (parent a x) ≤ owner a x
  donor : marked a x → dest a x ≠ parent a x ∧ past a (dest a x) ≤ owner a x

structure Form (a : Graph) : Prop where
  scope : inScope a
  plain : ∀ ⦃i⦄, IsCol a i → cell a i = BLBMS.col (cell a i).depth
  links : ∀ ⦃x⦄, IsHead a x → Link a x

variable {a b : Graph} {x y z t r k i j : Nat}

theorem slotLt.irrefl (r x : Nat) : ¬slotLt r x x := by unfold slotLt; omega

theorem slotLt.trans (h : slotLt r x y) (v : slotLt r y z) : slotLt r x z := by
  unfold slotLt at *
  omega

theorem slotLt.asymm (h : slotLt r x y) : ¬slotLt r y x :=
  fun u => slotLt.irrefl r x (h.trans u)

theorem slotLt.ne (h : slotLt r x y) : x ≠ y := by
  rintro rfl
  exact slotLt.irrefl _ _ h

theorem slotLe.refl (r x : Nat) : slotLe r x x := .inl rfl

theorem slotLt.trans_le (h : slotLt r x y) (v : slotLe r y z) : slotLt r x z := by
  rcases v with rfl|m
  · exact h
  exact h.trans m

theorem slotLe.trans_lt (h : slotLe r x y) (v : slotLt r y z) : slotLt r x z := by
  rcases h with rfl|m
  · exact v
  exact m.trans v

theorem slotLe.trans (h : slotLe r x y) (v : slotLe r y z) : slotLe r x z := by
  rcases h with rfl|m
  · exact v
  exact .inr (m.trans_le v)

theorem slotLe.not_lt (h : slotLe r x y) : ¬slotLt r y x :=
  fun k => slotLt.irrefl _ _ (h.trans_lt k)

theorem slotLe.antisymm (h : slotLe r x y) (v : slotLe r y x) : x = y :=
  h.resolve_right v.not_lt

theorem slot_trichotomy (r x y : Nat) : slotLt r x y ∨ x = y ∨ slotLt r y x := by
  unfold slotLt
  omega

theorem IsHead.site_eq (h : IsHead a x) : site a x = owner a x := by
  simp [site,h.kind]

theorem IsCol.site_eq (h : IsCol a x) : site a x = x := by simp [site,h.kind]

theorem site_le (a : Graph) (x : Nat) : site a x ≤ x := by
  unfold site; split
  · exact Nat.le_refl _
  exact owner_le _ _

theorem IsCol.slot (h : IsCol a r) : Slot a r r := ⟨h,.inl rfl⟩

theorem IsHead.slot (h : IsHead a x) (v : inScope a) : Slot a (owner a x) x :=
  ⟨h.ownerCol v,.inr (h.at_owner v)⟩

theorem Slot.site_eq (h : Slot a r x) : site a x = r := by
  rcases h.position with rfl|e
  · exact h.col.site_eq
  rw [(h.col.head e).site_eq,owner_equal e]

theorem Slot.unique (h : Slot a r x) (u : Slot a t x) : r = t :=
  h.site_eq.symm.trans u.site_eq

theorem Slot.bound (h : Slot a r x) : x < a.length := by
  rcases h.position with rfl|e
  · exact h.col.bound
  exact (head_within e).bound

theorem Slot.mem (h : Slot a r x) (p : x ≠ r) : x ∈ heads a r :=
  h.position.resolve_left p

theorem Slot.head (h : Slot a r x) (p : x ≠ r) : IsHead a x := h.col.head (h.mem p)

theorem Slot.head_of_lt (h : Slot a r x) (l : slotLt r x y) : IsHead a x := h.head l.1

theorem Slot.lt_end (h : Slot a r x) (e : IsHead a x) : slotLt r x r :=
  ⟨fun q => e.not_col (q.symm ▸ h.col),.inl rfl⟩

theorem Slot.pre (h : Slot a r x) (k : Slot a r y) (l : slotLt r x y) :
    past a x ≤ if y = r then past a r else y := by
  have p := h.mem l.1
  split
  · exact (head_within p).nested
  rename_i n
  exact head_disjoint p (k.mem n) (l.2.resolve_left n)

theorem Slot.before (_h : Slot a r x) (k : Slot a r y) (l : slotLt r x y)
    (e : IsHead a y) : x < y :=
  l.2.resolve_left (k.lt_end e).1

theorem Slot.actual (h : Slot a r x) (p : IsHead a x) : owner a x = r :=
  p.site_eq.symm.trans h.site_eq

theorem Form.link (s : Form a) (h : IsHead a x) : Link a x := s.links h

theorem Form.dest_lt (s : Form a) (h : IsHead a x) : dest a x < x :=
  Nat.lt_trans (s.link h).pastTarget (h.attached s.scope).1

theorem Form.donor (s : Form a) (h : IsHead a x) (l : marked a x) :
    IsHead a (dest a x) ∧ past a (dest a x) ≤ owner a x := by
  obtain ⟨p,d⟩ := (s.link h).donor l
  exact ⟨(s.link h).target.head p,d⟩

theorem Form.past_earlier (s : Form a) (h : IsHead a x)
    (q : Slot a (parent a x) y) (l : slotLt (parent a x) y (dest a x)) :
    past a y ≤ owner a x := by
  have r := s.link h
  have p := q.pre r.target l
  split at p
  · exact Nat.le_trans p (r.closed (by assumption))
  exact Nat.le_trans p (Nat.le_of_lt r.pastTarget)

end BLBMS
