import BLBMS.Vista

namespace BLBMS
set_option autoImplicit false

def Layer (a : Graph) (x : Nat) := (cell a x).depth = 0 ∨
  (cell a (owner a x)).depth + 1 = (cell a x).depth
def Allowed (a : Graph) (x : Nat) := (cell a x).column ∨
  (cell a x).addr < height a (owner a x)

variable {a b : Graph} {r l t d e x y i j n : Nat}

theorem at_scope (s : inScope a) (h : x < a.length) : Layer a x ∧ Allowed a x :=
  scope_at s h

theorem scope_of (u : ∀ x, x < a.length → Layer a x ∧ Allowed a x) : inScope a := by
  simp only [inScope,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  exact u

theorem Window.scope (p : Window a b n) (s : inScope a) (h : x < n) :
    Layer b x ∧ Allowed b x := by
  have q := Nat.lt_of_le_of_lt (owner_le a x) h
  have k := scope_at s (Nat.lt_of_lt_of_le h p.left)
  rw [p.depth h,p.depth q,p.kind h,p.addr h,p.vis q,p.own h] at k
  exact k

theorem Opening.prefix (q : Opening a r l) {y : Nat} (p : r < y)
    (h : y < l) : Within a r y := ⟨p,Nat.lt_of_lt_of_le h q.inside⟩

theorem Opening.head (q : Opening a r l) (p : l ≤ i) (h : i < a.length) :
    i ∈ heads a r ↔ (cell a i).depth = (cell a r).depth+1 ∧
      ∀ j, l ≤ j → j ≤ i → (cell a r).depth < (cell a j).depth := by
  have v := Nat.lt_of_lt_of_le q.beginLt p
  rw [head_spec,Within,past_spec v h,and_iff_right v,and_comm]
  exact and_congr_right fun _ =>
    ⟨fun e j u w => e _ (Nat.lt_of_lt_of_le q.beginLt u) w,
     fun e j u w => (Nat.lt_or_ge j l).elim (fun k => (q.prefix u k).depth) fun k => e _ k w⟩

theorem Mount.root_heads (m : Mount a b r l t d e) (p : l ≤ i) (h : i < a.length) :
    i+d ∈ BLBMS.heads b t ↔ i ∈ BLBMS.heads a r := by
  rw [m.source.head p h, m.target.head (Nat.add_le_add_right p d) (m.bound h),
    m.depth p h,m.base]
  constructor
  · rintro ⟨q,v⟩
    refine ⟨by omega,fun j f u => ?_⟩
    have z := v (j+d) (by omega) (by omega)
    rw [m.depth f (by omega)] at z
    omega
  rintro ⟨q,v⟩
  refine ⟨by omega,fun j f u => ?_⟩
  obtain ⟨j,g,k,rfl⟩ := m.late f (Nat.lt_of_le_of_lt u (m.bound h))
  rw [m.depth g k]
  exact Nat.add_lt_add_right (v j g (by omega)) _

theorem Mount.own_eq (m : Mount a b r l t d e) (v : inScope a) (q : l ≤ i)
    (h : i < a.length) (p : l ≤ owner a i) : owner b (i+d) = owner a i+d := by
  have k := m.source.beginLt
  have U := owner_lt (a := a) (by omega : 0 < i)
  have E : (cell a i).depth ≠ 0 := by
    intro z
    have y : owner a i = 0 := by
      have u : (List.range i).reverse.find? (fun _ => false) = none := by
        apply List.find?_eq_none.mpr; simp
      simp [owner,z,u]
    omega
  have w := owner_within v h E
  have s := (scope_at v h).1.resolve_left E
  apply owner_step (m.gap p w)
  rw [m.depth p (by omega),m.depth q h]
  omega

theorem Mount.own_root (m : Mount a b r l t d e) (s : inScope a) (u : l ≤ i)
    (p : IsHead a i) (v : owner a i = r) : owner b (i+d) = t := by
  have h := p.at_owner s
  rw [v] at h
  exact owner_equal ((m.root_heads u p.bound).mpr h)

theorem Opening.layer (q : Opening a r l) (u : Layer a r)
    (v : l ≤ x) (h : (cell a x).depth = (cell a r).depth) (k : x < a.length) :
    Layer a x := by
  rcases u with z|z
  · exact .inl (h.trans z)
  have q' := q.beginLt
  have L : BLBMS.owner a r < r := by
    apply Nat.lt_of_le_of_ne (owner_le _ _)
    intro e; rw [e] at z; omega
  right
  suffices E : BLBMS.owner a x = BLBMS.owner a r by rw [E,h,z]
  apply owner_is (by omega) (by omega)
  intro i a' b'
  rcases Nat.lt_trichotomy i r with g|rfl|g
  · rw [h]; exact owner_gap a' g
  · rw [h]; exact Nat.le_refl _
  rw [h]
  exact (visible_mem.mp (q.visible v k)).2.2 _ g (Nat.le_of_lt b')

theorem Mount.layer (m : Mount a b r l t d e) (v : inScope a) (A : Layer b t)
    (p : l ≤ i) (h : i < a.length) : Layer b (i+d) := by
  have q := m.source
  have H := q.floor p h
  rcases Nat.eq_or_lt_of_le H with w|w
  · apply m.target.layer A (by omega) _ (m.bound h)
    rw [m.base,m.depth p h,w]
  have E : (cell a i).depth ≠ 0 := by omega
  have f := owner_within v h E
  have c := (scope_at v h).1.resolve_left E
  have g := q.beginLt
  rcases Nat.lt_or_ge (owner a i) l with u|u
  · have K : owner a i = r := by
      rcases Nat.lt_trichotomy (owner a i) r with y|y|y
      · have := (f.right y (by omega)).depth; omega
      · exact y
      have b := (q.prefix y u).depth
      have Q := q.first (Nat.lt_of_le_of_lt p h)
      rcases Nat.eq_or_lt_of_le p with d|d
      · subst i; omega
      have := (f.right u p).depth
      omega
    rw [K] at c
    have B : i ∈ BLBMS.heads a r := by
      rw [K] at f
      exact head_spec.mpr ⟨f,c.symm⟩
    right
    rw [owner_equal ((m.root_heads p h).mpr B),m.base,m.depth p h]
    omega
  right
  rw [m.own_eq v p h u,m.depth u (Nat.lt_trans f.1 h),m.depth p h]
  omega

end BLBMS
