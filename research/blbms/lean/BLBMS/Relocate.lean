import BLBMS.Depth
/-! Relocation of the common prefix, the partners of earlier root heads,
and the contiguous suffix. Only vertices in these three parts are used
by the pointers of the suffix. -/
namespace BLBMS
set_option autoImplicit false

def Port (a : Graph) (r l x : Nat) :=
  x < r ∨ x = r ∨ (x ∈ heads a r ∧ x < l) ∨ l ≤ x

structure Relocate (a b : Graph) (r l t d e : Nat) (f : Nat → Nat) : Prop
    extends Mount a b r l t d e where
  old : Same a b l
  ahead : r ≤ t
  early : ∀ ⦃i⦄, i < r → f i = i
  start : f r = t
  lateEq : ∀ ⦃i⦄, l ≤ i → f i = i+d
  partners : ∀ ⦃x⦄, x ∈ heads a r → x < l →
    f x ∈ heads b t ∧ f x < l+d ∧ Ray b (f x) r x true
  ordered : ∀ ⦃x y⦄, x ∈ heads a r → y ∈ heads a r → x < y → y < l → f x < f y

variable {a b : Graph} {r l t d e u v x y z i j : Nat} {f : Nat → Nat}

theorem prior_visible (p : r ∈ visible a t) (q : r < x) (u : x ≤ t) :
    r ∈ visible a x := visible_back p q u

theorem slot_old (P : u ∈ visible a t) (q : r = t ∨ r ∈ visible a t)
    (w : Slot a u y) (k : y < t) (h : u < r) : y < r := by
  rcases q with rfl|q
  · exact k
  rcases w.position with rfl|g
  · exact h
  have c := visible_mem.mp q
  have l := (visible_mem.mp (visible_back P h (Nat.le_of_lt c.1))).2.2 r h (Nat.le_refl _)
  have p := w.col.kind
  have u := c.2.1
  have d := (head_mem g).2.2
  simp [Cell.column] at p u
  rcases Nat.lt_trichotomy y r with m|m|m
  · exact m
  · subst y; omega
  have v := (head_within g).right h (Nat.le_of_lt m)
  have F := v.depth
  have W := c.2.2 y m (Nat.le_of_lt k)
  omega

theorem Port.head (p : Port a r l x) (q : IsHead a x) (c : IsCol a r) :
    x < r ∨ (x ∈ heads a r ∧ x < l) ∨ l ≤ x := by
  rcases p with h|rfl|h|h
  · exact .inl h
  · exact (q.not_col c).elim
  · exact .inr (.inl h)
  exact .inr (.inr h)

theorem Port.slot (Q : Opening a r l) (h : IsCol a x) (p : Port a r l x) :
    x < r ∨ x = r ∨ l ≤ x := by
  rcases p with w|w|w|w
  · exact .inl w
  · exact .inr (.inl w)
  · exact (h.not_head (Q.col.head w.1)).elim
  exact .inr (.inr w)

theorem Port.site (Q : Opening a r l) (s : inScope a) (h : IsHead a x)
    (p : Port a r l x) : Port a r l (owner a x) := by
  rcases p.head h Q.col with w|w|w
  · exact .inl (Nat.lt_trans (h.attached s).1 w)
  · exact .inr (.inl (owner_equal w.1))
  rcases Q.owner s w h with k|k
  · exact .inr (.inl k)
  exact .inr (.inr (.inr k))

theorem Port.next (Q : Opening a r l) (s : Form a) (h : IsHead a x) (p : Port a r l x) :
    (parent a x < r ∧ dest a x < r) ∨ parent a x = r ∨ l ≤ parent a x := by
  have k := h.parent_lt s.scope
  have v := (s.link h).pastTarget
  rcases (p.site Q s.scope h).slot Q (h.ownerCol s.scope) with w|w|w
  · exact .inl ⟨by omega,by omega⟩
  · exact .inl ⟨by omega,by omega⟩
  have g := (root_address s.scope h.bound h.kind).1
  rcases Nat.lt_or_ge (parent a x) l with d|d
  · rcases Nat.eq_or_lt_of_le (Q.old_col w (h.ownerCol s.scope).bound g d) with e|e
    · exact .inr (.inl e)
    exact .inl ⟨e,slot_old g (.inr (Q.visible w (h.ownerCol s.scope).bound))
      (s.link h).target v e⟩
  exact .inr (.inr d)

theorem Port.goal (Q : Opening a r l) (s : Form a) (h : IsHead a x) (p : Port a r l x) :
    Port a r l (dest a x) := by
  have g := (s.link h).target
  rcases p.next Q s h with q|q|q
  · exact .inl q.2
  · rw [q] at g
    rcases Nat.lt_or_ge (dest a x) l with u|u
    · exact .inr (g.position.imp_right fun d => .inl ⟨d,u⟩)
    exact .inr (.inr (.inr u))
  have := Nat.le_trans q (show parent a x ≤ dest a x by
    rw [← g.site_eq]; exact site_le _ _)
  exact .inr (.inr (.inr this))

theorem Relocate.strict (m : Relocate a b r l t d e f)
    (h : Port a r l x) (k : Port a r l y) (p : x < y) : f x < f y := by
  have g := m.source.beginLt
  have j := m.target.beginLt
  have A := m.ahead
  rcases h with w|w|⟨w,u⟩|w
  · rw [m.early w]
    rcases k with v|v|⟨v,i⟩|v
    · rw [m.early v]; exact p
    · rw [v,m.start]; omega
    · exact Nat.lt_trans (Nat.lt_of_lt_of_le w A) (head_mem (m.partners v i).1).1
    rw [m.lateEq v]; omega
  · subst x
    rw [m.start]
    rcases k with v|v|⟨v,i⟩|v
    · omega
    · omega
    · exact (head_mem (m.partners v i).1).1
    rw [m.lateEq v]; omega
  · have := (head_mem w).1
    rcases k with v|v|⟨v,i⟩|v
    · omega
    · omega
    · exact m.ordered w v p i
    have := (m.partners w u).2.1
    rw [m.lateEq v]; omega
  rw [m.lateEq w,m.lateEq (by omega : l ≤ y)]
  omega

theorem Relocate.lt_slot (m : Relocate a b r l t d e f) (q : Port a r l u)
    (h : Port a r l x) (k : Port a r l y) (v : Slot a u x) (p : slotLt u x y) :
    slotLt (f u) (f x) (f y) := by
  have l := (head_mem (v.mem p.1)).1
  exact ⟨(Nat.ne_of_lt (m.strict q h l)).symm,
    p.2.imp (congrArg f) (m.strict h k)⟩

theorem Relocate.root_head (m : Relocate a b r l t d e f) (h : x ∈ BLBMS.heads a r) :
    f x ∈ BLBMS.heads b t := by
  rcases Nat.lt_or_ge x l with q|q
  · exact (m.partners h q).1
  rw [m.lateEq q]
  exact (m.root_heads q (head_within h).bound).mpr h

theorem Relocate.slot (m : Relocate a b r l t d e f) (p : Slot a u x)
    (g : (u < r ∧ x < r) ∨ u = r ∨ l ≤ u) : Slot b (f u) (f x) := by
  rcases g with ⟨v,w⟩|v|v
  · rw [m.early v,m.early w]
    exact m.old.key.slot (Nat.lt_trans w m.source.beginLt) p
  · subst u
    rw [m.start]
    exact ⟨m.target.col,p.position.imp (fun h => (congrArg f h).trans m.start) m.root_head⟩
  rw [m.lateEq v]
  refine ⟨m.col v p.col,?_⟩
  rcases p.position with k|k
  · left; rw [k,m.lateEq v]
  right
  have h := Nat.le_trans v (Nat.le_of_lt (head_mem k).1)
  rw [m.lateEq h]
  exact (m.heads v h p.col.bound p.bound).mpr k

theorem Relocate.owner (m : Relocate a b r l t d e f) (s : inScope a)
    (h : l ≤ x) (q : IsHead a x) : BLBMS.owner b (x+d) = f (BLBMS.owner a x) := by
  rcases m.source.owner s h q with v|v
  · rw [m.own_root s h q v,v,m.start]
  rw [m.own_eq s h q.bound v,m.lateEq v]

end BLBMS
