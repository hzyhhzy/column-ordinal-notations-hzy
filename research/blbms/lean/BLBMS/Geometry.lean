import BLBMS.Scripts

namespace BLBMS
set_option autoImplicit false

/-- Every vertex has a parity, including a column with no children. -/
structure IsCol (a : Graph) (i : Nat) : Prop where
  bound : i < a.length
  kind : (cell a i).column = true

structure IsHead (a : Graph) (i : Nat) : Prop where
  bound : i < a.length
  kind : (cell a i).column = false

def Within (a : Graph) (i j : Nat) := i < j ∧ j < past a i

variable {a b : Graph} {i j k l r t x y z : Nat}

theorem vertex (h : i < a.length) : IsCol a i ∨ IsHead a i := by
  cases e : (cell a i).column with
  | false => exact .inr ⟨h,e⟩
  | true => exact .inl ⟨h,e⟩

theorem IsHead.not_col (p : IsHead a i) : ¬IsCol a i := by
  intro h
  have := p.kind.symm.trans h.kind
  contradiction

theorem IsCol.not_head (p : IsCol a i) : ¬IsHead a i := fun e => e.not_col p

theorem cell_eq_get (h : i < a.length) : cell a i = a[i] := by simp [cell,h]

theorem past_gt (h : i < a.length) : i < past a i := by
  unfold past
  cases e : (interval (i+1) a.length).find? (fun j =>
      decide ((cell a j).depth ≤ (cell a i).depth)) with
  | none => exact h
  | some j => exact (interval_mem.mp (List.mem_of_find?_eq_some e)).1

theorem past_min (h : i < j) (_u : j < a.length)
    (p : (cell a j).depth ≤ (cell a i).depth) : past a i ≤ j :=
  Nat.le_of_not_lt fun v => Nat.not_le_of_lt (past_gap h v) p

theorem past_spec (h : i < j) (l : j < a.length) :
    j < past a i ↔ ∀ z, i < z → z ≤ j → (cell a i).depth < (cell a z).depth := by
  refine ⟨fun p z u v => past_gap u (Nat.lt_of_le_of_lt v p),fun p => ?_⟩
  apply Nat.lt_of_not_ge
  intro e
  have w := p _ (past_gt (Nat.lt_trans h l)) e
  exact Nat.not_le_of_lt w (past_depth (Nat.lt_of_le_of_lt e l))

theorem Within.depth (h : Within a i j) : (cell a i).depth < (cell a j).depth :=
  past_gap h.1 h.2

theorem Within.bound (h : Within a i j) : j < a.length :=
  Nat.lt_of_lt_of_le h.2 (past_le _ _)

theorem Within.nested (h : Within a i j) : past a j ≤ past a i := by
  by_cases e : past a i < a.length
  · exact past_min h.2 e (Nat.le_trans (past_depth e) (Nat.le_of_lt h.depth))
  exact Nat.le_trans (past_le _ _) (Nat.le_of_not_lt e)

theorem Within.trans (h : Within a i j) (p : Within a j k) : Within a i k :=
  ⟨Nat.lt_trans h.1 p.1,Nat.lt_of_lt_of_le p.2 h.nested⟩

theorem Within.right (h : Within a i k) (p : i < j) (q : j ≤ k) : Within a i j :=
  ⟨p,Nat.lt_of_le_of_lt q h.2⟩

theorem Within.chain (h : Within a i k) (p : Within a j k) :
    Within a i j ∨ i = j ∨ Within a j i := by
  rcases Nat.lt_trichotomy i j with l|e|l
  · exact .inl (h.right l (Nat.le_of_lt p.1))
  · exact .inr (.inl e)
  exact .inr (.inr (p.right l (Nat.le_of_lt h.1)))

theorem Within.unique (h : Within a i k) (p : Within a j k)
    (e : (cell a i).depth = (cell a j).depth) : i = j := by
  rcases h.chain p with m|d|m
  · have := m.depth; omega
  · exact d
  have := m.depth; omega

theorem scope_owner_lt (s : inScope a) (b : i < a.length)
    (u : (cell a i).depth ≠ 0) : owner a i < i := by
  have p := (scope_at s b).1.resolve_left u
  apply Nat.lt_of_le_of_ne (owner_le _ _)
  intro e
  rw [e] at p
  omega

theorem owner_within (s : inScope a) (b : i < a.length) (u : (cell a i).depth ≠ 0) :
    Within a (owner a i) i := by
  have p := (scope_at s b).1.resolve_left u
  have l := scope_owner_lt s b u
  refine ⟨l,(past_spec l b).mpr ?_⟩
  intro j h d
  rcases Nat.eq_or_lt_of_le d with rfl|z
  · omega
  have := owner_gap h z
  omega

theorem IsHead.pos (e : IsHead a x) : (cell a x).depth ≠ 0 := by
  have k := e.kind
  unfold Cell.column at k
  simp at k
  omega

theorem IsHead.attached (e : IsHead a x) (s : inScope a) :
    Within a (owner a x) x :=
  owner_within s e.bound e.pos

theorem IsHead.at_owner (e : IsHead a x) (s : inScope a) :
    x ∈ heads a (owner a x) := by
  have w := e.attached s
  have q := (head_scope s e.bound e.kind).1
  simp only [heads,List.mem_filter,interval_mem,beq_iff_eq]
  exact ⟨⟨w.1,w.2⟩,q.symm⟩

theorem IsHead.ownerCol (e : IsHead a x) (s : inScope a) : IsCol a (owner a x) := by
  refine ⟨Nat.lt_trans (e.attached s).1 e.bound,?_⟩
  have m := (head_scope s e.bound e.kind).1
  have h := e.kind
  unfold Cell.column at *
  simp at h ⊢
  omega

theorem IsCol.head (p : IsCol a r) (l : x ∈ heads a r) : IsHead a x := by
  obtain ⟨_,v,h⟩ := head_mem l
  refine ⟨Nat.lt_of_lt_of_le v (past_le _ _),?_⟩
  have k := p.kind
  unfold Cell.column at *
  simp at k ⊢
  omega

theorem head_within (e : x ∈ heads a t) : Within a t x :=
  ⟨(head_mem e).1,(head_mem e).2.1⟩

theorem head_disjoint (u : x ∈ heads a t) (v : y ∈ heads a t) (l : x < y) :
    past a x ≤ y := by
  have d := (head_mem u).2.2
  have e := (head_mem v).2.2
  exact past_min l (head_within v).bound (by omega)

theorem visible_trans (p : i ∈ visible a j) (q : j ∈ visible a k) : i ∈ visible a k := by
  obtain ⟨s,h⟩ := visible_split q
  rw [h]
  exact List.mem_append_left _ p

theorem visible_back (p : i ∈ visible a k) (l : i < j) (h : j ≤ k) :
    i ∈ visible a j := by
  obtain ⟨_,b,d⟩ := visible_mem.mp p
  exact visible_mem.mpr ⟨l,b,fun z x y => d _ x (Nat.le_trans y h)⟩

theorem visible_lt (p : i ∈ visible a j) :
    (visible a i).length < (visible a j).length := by
  obtain ⟨s,h⟩ := visible_split p
  rw [h]; simp

theorem visible_depth (p : i ∈ visible a j) : (cell a i).depth ≤ (cell a j).depth :=
  (visible_mem.mp p).2.2 _ (visible_mem.mp p).1 (Nat.le_refl _)

theorem visible_order (p : i ∈ visible a k) (q : j ∈ visible a k) :
    (visible a i).length < (visible a j).length ↔ i < j := by
  constructor
  · intro v
    rcases Nat.lt_trichotomy i j with l|e|l
    · exact l
    · subst j; omega
    have h := visible_lt (visible_back q l (Nat.le_of_lt (visible_mem.mp p).1))
    omega
  intro l
  exact visible_lt (visible_back p l (Nat.le_of_lt (visible_mem.mp q).1))

theorem visible_address (p : i ∈ visible a k) :
    (visible a k)[(visible a i).length]? = some i := by
  obtain ⟨s,h⟩ := visible_split p
  rw [h]
  simp

theorem parent_eq (p : r ∈ visible a (owner a x))
    (v : (cell a x).addr = (visible a r).length) : parent a x = r := by
  rw [parent,v,visible_address p]
  rfl

theorem IsHead.parentCol (p : IsHead a x) (s : inScope a) :
    IsCol a (parent a x) := by
  have k := visible_mem.mp (root_address s p.bound p.kind).1
  exact ⟨Nat.lt_trans k.1 (p.ownerCol s).bound,k.2.1⟩

theorem IsHead.parent_lt (p : IsHead a x) (s : inScope a) :
    parent a x < owner a x := (visible_mem.mp (root_address s p.bound p.kind).1).1

end BLBMS
