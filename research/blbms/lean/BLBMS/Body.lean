import BLBMS.Insert
/-! The unshadowed part of a height. The root itself does not block
access to its own height. Nested stars hide their proper descendants. -/
namespace BLBMS
set_option autoImplicit false

def Face (a : Graph) (h x : Nat) :=
  Within a h x ∧ ∀ z, Within a h z → Within a z x → ¬marked a z

variable {a : Graph} {h x y t r z v d : Nat}

theorem Within.older (p : Within a x y) (g : y ∈ visible a t) (k : t < a.length) :
    Within a x t := by
  obtain ⟨l,_,f⟩ := visible_mem.mp g
  refine ⟨Nat.lt_trans p.1 l,Nat.lt_of_not_ge ?_⟩
  intro w
  have L := f _ p.2 w
  have q := past_gap p.1 p.2
  have := past_depth (Nat.lt_of_le_of_lt w k)
  omega

theorem Within.container (p : Within a z x) (e : x ∈ heads a r) :
    z = r ∨ Within a z r := by
  rcases p.chain (head_within e) with q|q|q
  · exact .inr q
  · exact .inl q
  have := p.depth
  have := q.depth
  have := (head_mem e).2.2
  omega

theorem Within.in_slot (p : Within a z x) (e : Slot a r x) (m : IsHead a z) :
    Within a z r := by
  rcases e.position with rfl|v
  · exact p
  exact (p.container v).resolve_left fun q => m.not_col (q.symm ▸ e.col)

theorem Within.into_slot (p : Within a z r) (e : Slot a r x) : Within a z x := by
  rcases e.position with rfl|h
  · exact p
  exact p.trans (head_within h)

theorem Form.star_head (s : Form a) (h : x < a.length) (m : marked a x) : IsHead a x := by
  rcases vertex h with e|e
  · unfold marked at m
    rw [s.plain e] at m
    contradiction
  exact e

theorem Within.propagate (m : IsHead a z) (p : Within a z (dest a x))
    (s : Form a) (e : IsHead a x) : Within a z x :=
  ((p.in_slot (s.link e).target m).older (root_address s.scope e.bound e.kind).1
    (e.ownerCol s.scope).bound).trans
    (e.attached s.scope)

theorem Face.goal (p : Face a h x) (s : Form a) (e : IsHead a x) (v : h < dest a x) :
    Face a h (dest a x) := by
  refine ⟨p.1.right v (Nat.le_of_lt (s.dest_lt e)),?_⟩
  intro z t l m
  exact p.2 _ t (l.propagate (s.star_head t.bound m) s e) m

theorem Face.container (p : Face a h x) (q : Within a h y) (v : Within a y x) :
    Face a h y :=
  ⟨q,fun _ l m => p.2 _ l (m.trans v)⟩

theorem Face.col (p : Face a h x) (s : Form a)
    (e : IsHead a x) (j : IsHead a h) : Face a h (owner a x) := by
  have w := (p.1.container (e.at_owner s.scope)).resolve_left fun q =>
    j.not_col (q.symm ▸ e.ownerCol s.scope)
  exact p.container w (e.attached s.scope)

theorem Face.direct (p : Face a h r) (q : IsCol a r) (s : Form a)
    (m : x ∈ heads a r) : Face a h x := by
  refine ⟨p.1.trans (head_within m),?_⟩
  intro z w g v
  exact p.2 _ w (g.in_slot ⟨q,.inr m⟩ (s.star_head w.bound v)) v

theorem inner_slot (s : Form a) (q : IsHead a h) (v : Within a h x)
    (e : IsHead a x) (k : dest a x ≤ h) :
    dest a x < owner a h ∨ dest a x ∈ heads a (owner a h) := by
  have R := q.ownerCol s.scope
  have j := (v.container (e.at_owner s.scope)).resolve_left
    fun w => q.not_col (w.symm ▸ e.ownerCol s.scope)
  have K := (s.link e).target
  have A := (root_address s.scope e.bound e.kind).1
  have O := (q.attached s.scope).trans j
  have B : owner a h ∈ visible a (owner a x) :=
    visible_mem.mpr ⟨O.1,R.kind,fun _ l m => Nat.le_of_lt (O.right l m).depth⟩
  have L : parent a x ≤ dest a x := by rw [←K.site_eq]; exact site_le _ _
  rcases Nat.lt_trichotomy (parent a x) (owner a h) with p|p|p
  · exact .inl (slot_old A (.inr B) K (s.link e).pastTarget p)
  · right
    have g := s.link e
    have N : dest a x ≠ parent a x := by
      intro u
      have d := g.closed u
      rw [p] at d
      exact Nat.not_le_of_lt O.2 d
    exact p ▸ K.mem N
  have m := (q.attached s.scope).1
  have V := O.right p (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans L k) j.1))
  have C := V.depth
  have d := (head_scope s.scope q.bound q.kind).1
  rcases Nat.eq_or_lt_of_le (Nat.le_trans L k) with g|g
  · exact (q.not_col (g ▸ K.col)).elim
  have b := (visible_mem.mp A).2.2 _ g (Nat.le_of_lt j.1)
  have u := K.col.kind
  have w := q.kind
  simp [Cell.column] at u w
  omega

end BLBMS
