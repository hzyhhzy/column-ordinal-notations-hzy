import BLBMS.Relocate

namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r l t d e u v x y z i j n : Nat} {f : Nat → Nat}

theorem Port.position (q : Opening a r l) (s : inScope a)
    (p : Port a r l x) (h : Slot a u x) :
    (u < r ∧ x < r) ∨ u = r ∨ l ≤ u := by
  rcases p with m|m|⟨m,_⟩|m
  · exact .inl ⟨Nat.lt_of_le_of_lt (by rw [← h.site_eq]; exact site_le _ _) m,m⟩
  · subst x
    exact .inr (.inl (h.unique q.col.slot))
  · exact .inr (.inl (h.unique ⟨q.col,.inr m⟩))
  rcases h.position with g|g
  · exact .inr (.inr (g ▸ m))
  exact .inr (by rw [← owner_equal g]; exact q.owner s m (h.col.head g))

theorem Port.pos (q : Opening a r l) (s : inScope a)
    (p : Port a r l x) (h : Slot a u x) : Port a r l u := by
  rcases p.position q s h with w|w|w
  · exact .inl w.1
  · exact .inr (.inl w)
  exact .inr (.inr (.inr w))

theorem Port.root (q : Opening a r l) (s : Form a)
    (p : Port a r l x) (h : IsHead a x) : Port a r l (parent a x) :=
  (p.goal q s h).pos q s.scope (s.link h).target

/-- Internal addresses are shifted by the change in root address. -/
def Updated (a b : Graph) (r t d x : Nat) :=
  (cell b (x+d)).addr = if height a r ≤ (cell a x).addr then
        (cell a x).addr + (height b t - height a r) else (cell a x).addr

structure Carried (a b : Graph) (r t d x : Nat) (f : Nat → Nat) : Prop where
  addr : Updated a b r t d x
  fixed : dest b (x+d) = f (dest a x)
  star : (cell b (x+d)).star = (cell a x).star

structure Transport (a b : Graph) (r l t d e : Nat) (f : Nat → Nat) : Prop
    extends Relocate a b r l t d e f where
  view : r = t ∨ r ∈ visible b t
  sourceForm : Form a

theorem Transport.above (m : Transport a b r l t d e f) : height a r ≤ height b t := by
  rw [height,height,m.old.key.vis m.source.beginLt]
  rcases m.view with h|h
  · rw [h]; exact Nat.le_refl _
  exact Nat.le_of_lt (visible_lt h)

theorem Transport.ext_vis (m : Transport a b r l t d e f) (v : i ∈ visible a r) :
    i ∈ visible b t := by
  rw [m.old.key.vis m.source.beginLt] at v
  rcases m.view with h|h
  · exact h ▸ v
  exact visible_trans v h

theorem Transport.moved_vis (m : Transport a b r l t d e f) (p : i ∈ visible a u)
    (q : u = r ∨ l ≤ u) (h : u < a.length) :
    f i ∈ visible b (f u) := by
  rcases q with rfl|q
  · rw [m.early (visible_mem.mp p).1,m.start]; exact m.ext_vis p
  rw [m.lateEq q]
  have N := m.target.visible (Nat.add_le_add_right q d) (m.bound h)
  rcases Nat.lt_or_ge i l with l'|l'
  · rcases Nat.eq_or_lt_of_le (m.source.old_col q h p l') with v|v
    · rw [v,m.start]; exact N
    rw [m.early v]
    exact visible_trans (m.ext_vis (visible_back p v (by have := m.source.beginLt; omega))) N
  rw [m.lateEq l']
  exact (m.toMount.visible l' h).mpr p

theorem Transport.moved_height (m : Transport a b r l t d e f) (p : i ∈ visible a u)
    (q : u = r ∨ l ≤ u) (h : u < a.length) :
    height b (f i) = if height a r ≤ height a i then
      height a i + (height b t - height a r) else height a i := by
  rcases Nat.lt_trichotomy i r with w|w|w
  · have n : i ∈ visible a r := by
      apply visible_back p w
      rcases q with q|q <;> have := m.source.beginLt <;> omega
    have v : height a i < height a r := visible_lt n
    rw [if_neg (by omega),m.early w,height,height,m.old.key.vis
      (Nat.lt_trans w m.source.beginLt)]
  · subst i
    have := m.above
    rw [m.start,if_pos (Nat.le_refl _)]
    omega
  have A := (visible_mem.mp p).1
  have Q := q.resolve_left (by omega)
  have L : l ≤ i := Nat.le_of_not_gt fun v => Nat.not_le_of_lt w (m.source.old_col Q h p v)
  have v : height a r < height a i := visible_lt (m.source.visible L (Nat.lt_trans A h))
  have B := m.above
  rw [if_pos (Nat.le_of_lt v),m.lateEq L]
  exact m.toMount.height L (Nat.lt_trans A h) (by omega)

theorem Transport.address (m : Transport a b r l t d e f) (p : l ≤ x)
    (q : IsHead a x) (c : Updated a b r t d x) :
    f (parent a x) ∈ visible b (BLBMS.owner b (x+d)) ∧
      (cell b (x+d)).addr = height b (f (parent a x)) := by
  have s := m.sourceForm.scope
  have k := m.source.owner s p q
  obtain ⟨g,w⟩ := root_address s q.bound q.kind
  have h := (q.ownerCol s).bound
  rw [m.owner s p q]
  refine ⟨m.moved_vis g k h,?_⟩
  change height a (parent a x) = _ at w
  rw [m.moved_height g k h,w]
  exact c

theorem Transport.parent (m : Transport a b r l t d e f) (p : l ≤ x)
    (q : IsHead a x) (c : Updated a b r t d x) :
    BLBMS.parent b (x+d) = f (BLBMS.parent a x) :=
  parent_eq (m.address p q c).1 (m.address p q c).2

theorem Transport.allowed (m : Transport a b r l t d e f) (p : l ≤ x)
    (q : IsHead a x) (c : Updated a b r t d x) : Allowed b (x+d) := by
  right
  rw [(m.address p q c).2]
  exact visible_lt (m.address p q c).1

theorem Transport.before (m : Transport a b r l t d e f) (p : l ≤ x)
    (q : IsHead a x) (g : past a (dest a x) ≤ BLBMS.owner a x) :
    past b (f (dest a x)) ≤ f (BLBMS.owner a x) := by
  have s := m.sourceForm
  have O := m.source.owner s.scope p q
  have h := (q.ownerCol s.scope).bound
  have V := (s.link q).target
  have K : Port a r l x := .inr (.inr (.inr p))
  have k := K.goal m.source s q
  rcases k with z|z|⟨z,w⟩|z
  · have A := m.source.external z O h g
    have B := m.old.key.past_eq (Nat.lt_of_le_of_lt A m.source.beginLt)
    rw [m.early z,← B]
    have Q := m.target.beginLt
    have W := m.ahead
    rcases O with v|v
    · rw [v,m.start]; omega
    rw [m.lateEq v]; omega
  · have u := (s.link q).pastTarget
    have w := O.resolve_left (by omega)
    have H : past a r ≤ BLBMS.owner a x := z ▸ g
    have L := m.source.inside
    have J := past_depth (Nat.lt_of_le_of_lt H h)
    have B := m.target.beginLt
    rw [z,m.start,m.lateEq w]
    refine Nat.le_trans ?_ (Nat.add_le_add_right H d)
    apply past_min (by omega) (m.bound (Nat.lt_of_le_of_lt H h))
    rw [m.depth L (Nat.lt_of_le_of_lt H h),m.base]
    exact Nat.add_le_add_right J _
  · have u := (s.link q).pastTarget
    have Y := (head_mem z).1
    have C := O.resolve_left (by omega)
    have M := m.partners z w
    rw [m.lateEq C]
    exact Nat.le_trans (m.target.ends M.1 M.2.1) (Nat.add_le_add_right C d)
  have G := (s.link q).pastTarget
  have R := Nat.le_trans z (Nat.le_of_lt G)
  rw [m.lateEq R,m.lateEq z,m.toMount.past z V.bound]
  exact Nat.add_le_add_right g _

theorem Transport.link (m : Transport a b r l t d e f) (p : l ≤ x)
    (q : IsHead a x) (c : Carried a b r t d x f) : Link b (x+d) := by
  have s := m.sourceForm
  have u := s.link q
  have k : Port a r l x := .inr (.inr (.inr p))
  have A := k.goal m.source s q
  have B := k.site m.source s.scope q
  have R := k.root m.source s q
  have U := m.slot u.target (k.next m.source s q)
  constructor
  · rw [c.fixed,m.parent p q c.addr]
    exact U
  · rw [c.fixed,m.owner s.scope p q]
    exact m.strict A B u.pastTarget
  · rw [c.fixed,m.parent p q c.addr,m.owner s.scope p q]
    intro E
    have g : dest a x = BLBMS.parent a x := by
      rcases u.target.position with h|h
      · exact h
      exact (Nat.ne_of_lt (m.strict R A (head_mem h).1) E.symm).elim
    rw [← E]
    exact m.before p q (by rw [g]; exact u.closed g)
  unfold marked
  rw [c.star,c.fixed,m.parent p q c.addr,m.owner s.scope p q]
  intro z
  have v := u.donor z
  exact ⟨(Nat.ne_of_lt (m.strict R A (head_mem (u.target.mem v.1)).1)).symm,
    m.before p q v.2⟩

end BLBMS
