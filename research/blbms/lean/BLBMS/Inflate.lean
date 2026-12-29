import BLBMS.Stage
/-! Insert a complete block immediately before a head. Old vertices
retain the relative depth tests which determine ownership and visibility. -/
namespace BLBMS
set_option autoImplicit false

structure Inflate (a b : Graph) (i w : Nat) : Prop where
  form : Form a
  head : IsHead a i
  width : 0 < w
  len : b.length = a.length+w
  fixed : Same a b i
  depth : ∀ ⦃x⦄, x < a.length → (cell b (leap i w x)).depth = (cell a x).depth
  start : (cell b i).depth = (cell a i).depth
  high : ∀ ⦃x⦄, i < x → x < i+w → (cell a i).depth < (cell b x).depth
  name : ∀ ⦃x⦄, IsHead a x → (cell b (leap i w x)).addr = (cell a x).addr
  mark : ∀ ⦃x⦄, IsHead a x → (cell b (leap i w x)).star = (cell a x).star
  goal : ∀ ⦃x⦄, IsHead a x → dest b (leap i w x) = leap i w (dest a x)
  plain : ∀ ⦃x⦄, IsCol a x → cell b (leap i w x) = col (cell b (leap i w x)).depth

variable {a b : Graph} {i w t r x y j z l : Nat}

theorem leap_lower (h : x < i) (w : Nat) : leap i w x = x := if_pos h
theorem leap_upper (h : i ≤ x) (w : Nat) : leap i w x = x+w := if_neg (Nat.not_lt.mpr h)
@[simp] theorem leap_at (i w : Nat) : leap i w i = i+w := leap_upper (Nat.le_refl _) _

@[simp] theorem leap_lt : leap i w x < leap i w y ↔ x < y := by
  unfold leap; split <;> split <;> omega
@[simp] theorem leap_le : leap i w x ≤ leap i w y ↔ x ≤ y := by
  unfold leap; split <;> split <;> omega
@[simp] theorem leap_eq : leap i w x = leap i w y ↔ x = y := by
  unfold leap; split <;> split <;> omega

theorem Inflate.bound (p : Inflate a b i w) (h : x < a.length) :
    leap i w x < b.length := by rw [p.len]; unfold leap; split <;> omega

theorem Inflate.cases (p : Inflate a b i w) (h : y < b.length) :
    (∃ x, x < a.length ∧ y = leap i w x) ∨ i ≤ y ∧ y < i+w := by
  have u := p.len
  have L := p.head.bound
  rcases Nat.lt_or_ge y i with v|v
  · exact .inl ⟨y,by omega,(leap_lower v _).symm⟩
  rcases Nat.lt_or_ge y (i+w) with k|k
  · exact .inr ⟨v,k⟩
  exact .inl ⟨y-w,by omega,by rw [leap_upper (by omega : i ≤ y-w)]; omega⟩

theorem Inflate.kind (p : Inflate a b i w) (h : x < a.length) :
    (cell b (leap i w x)).column = (cell a x).column := by
  rw [Cell.column,p.depth h,Cell.column]

theorem Inflate.col (p : Inflate a b i w) (h : IsCol a x) :
    IsCol b (leap i w x) := ⟨p.bound h.bound,(p.kind h.bound).trans h.kind⟩

theorem Inflate.ishead (p : Inflate a b i w) (h : IsHead a x) :
    IsHead b (leap i w x) := ⟨p.bound h.bound,(p.kind h.bound).trans h.kind⟩

theorem Inflate.between (p : Inflate a b i w) (h : leap i w x < j)
    (v : j ≤ leap i w y) (s : y < a.length) :
    ∃ k, x < k ∧ k ≤ y ∧ (cell a k).depth ≤ (cell b j).depth := by
  rcases p.cases (Nat.lt_of_le_of_lt v (p.bound s)) with ⟨k,q,rfl⟩|⟨f,g⟩
  · exact ⟨k,leap_lt.mp h,leap_le.mp v,by rw [p.depth q];exact Nat.le_refl _⟩
  unfold leap at h v
  split at h <;> split at v <;> try omega
  refine ⟨i,by omega,by omega,?_⟩
  rcases Nat.eq_or_lt_of_le f with rfl|e
  · rw [p.start]; exact Nat.le_refl _
  exact Nat.le_of_lt (p.high e g)

theorem Inflate.within (p : Inflate a b i w) (v : y < a.length) :
    Within b (leap i w x) (leap i w y) ↔ Within a x y := by
  rw [Within,Within,leap_lt]
  apply and_congr_right
  intro l
  have L := Nat.lt_trans l v
  rw [past_spec (leap_lt.mpr l) (p.bound v),past_spec l v,p.depth L]
  constructor
  · intro h j u m
    have k := h (leap i w j) (leap_lt.mpr u) (leap_le.mpr m)
    rwa [p.depth (Nat.lt_of_le_of_lt m v)] at k
  intro h j u m
  obtain ⟨k,t,r,f⟩ := p.between u m v
  exact Nat.lt_of_lt_of_le (h k t r) f

theorem Inflate.ends (p : Inflate a b i w) (l : past a x ≤ y)
    (v : y < a.length) (h : x < y) : past b (leap i w x) ≤ leap i w y :=
  Nat.le_of_not_gt fun q => Nat.not_lt_of_ge l ((p.within v).mp ⟨leap_lt.mpr h,q⟩).2

theorem Inflate.owner (p : Inflate a b i w) (h : x < a.length)
    (u : (cell a x).depth ≠ 0) : BLBMS.owner b (leap i w x) = leap i w (BLBMS.owner a x) := by
  have z := owner_within p.form.scope h u
  exact owner_step ((p.within h).mpr z) (by
    rw [p.depth (Nat.lt_trans z.1 h),p.depth h]; exact (scope_at p.form.scope h).1.resolve_left u)

theorem Inflate.mem (p : Inflate a b i w) (h : x < a.length) (q : t < a.length) :
    leap i w x ∈ heads b (leap i w t) ↔ x ∈ heads a t := by
  rw [head_spec,head_spec,p.within h,p.depth h,p.depth q]

theorem Inflate.vis (p : Inflate a b i w) (k : t < a.length) :
    leap i w x ∈ visible b (leap i w t) ↔ x ∈ visible a t := by
  rw [visible_mem,visible_mem,leap_lt]
  apply and_congr_right
  intro h
  have u := Nat.lt_trans h k
  rw [p.kind u,p.depth u]
  apply and_congr_right
  intro _
  constructor
  · intro v j l m
    have f := v (leap i w j) (leap_lt.mpr l) (leap_le.mpr m)
    rwa [p.depth (Nat.lt_of_le_of_lt m k)] at f
  intro v j l m
  obtain ⟨z,e,f,q⟩ := p.between l m k
  exact Nat.le_trans (v _ e f) q

theorem Inflate.outside (p : Inflate a b i w) (s : t < a.length)
    (h : x ∈ visible b (leap i w t)) : ∃ y, x = leap i w y := by
  obtain ⟨u,v,r⟩ := visible_mem.mp h
  rcases p.cases (Nat.lt_trans u (p.bound s)) with ⟨y,_,q⟩|⟨d,e⟩
  · exact ⟨y,q⟩
  have k : i ≤ t := by unfold leap at u; split at u <;> omega
  rcases Nat.eq_or_lt_of_le d with l|l
  · subst x
    rw [Cell.column,p.start] at v
    exact (p.head.not_col ⟨p.head.bound,v⟩).elim
  have z := r (leap i w i) (by simpa using e) (leap_le.mpr k)
  rw [p.depth p.head.bound] at z
  exact (Nat.not_le_of_lt (p.high l e) z).elim

theorem Inflate.view (p : Inflate a b i w) (k : t < a.length) :
    visible b (leap i w t) = (visible a t).map (leap i w) := by
  apply Asc.congr (asc_vis _ _)
  · exact List.pairwise_map.mpr (List.Pairwise.imp (fun h => leap_lt.mpr h) (asc_vis _ _))
  intro x
  rw [List.mem_map]
  constructor
  · intro v
    obtain ⟨y,rfl⟩ := p.outside k v
    exact ⟨_,(p.vis k).mp v,rfl⟩
  rintro ⟨y,w,rfl⟩; exact (p.vis k).mpr w

theorem Inflate.height (p : Inflate a b i w) (h : t < a.length) :
    BLBMS.height b (leap i w t) = BLBMS.height a t := by
  rw [BLBMS.height,p.view h,List.length_map]; rfl

theorem Inflate.parent (p : Inflate a b i w) (h : IsHead a x) :
    BLBMS.parent b (leap i w x) = leap i w (BLBMS.parent a x) := by
  obtain ⟨v,m⟩ := root_address p.form.scope h.bound h.kind
  apply parent_eq
  · rw [p.owner h.bound h.pos]; exact (p.vis (h.ownerCol p.form.scope).bound).mpr v
  rw [p.name h,←m]
  exact (p.height (h.parentCol p.form.scope).bound).symm

end BLBMS
