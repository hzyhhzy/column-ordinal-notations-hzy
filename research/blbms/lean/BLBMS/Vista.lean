import BLBMS.Opening
/-! Above a cut, the visible list is the old stack through the cut
column followed by the surviving columns of the appended part. -/
namespace BLBMS
set_option autoImplicit false

def trail (a : Graph) (l x : Nat) := (interval l x).filter (stays a x)
def height (a : Graph) (r : Nat) := (visible a r).length

variable {a b : Graph} {i j k l x y z r t n d : Nat}

theorem asc_vis (a : Graph) (x : Nat) : Asc (visible a x) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem trail_mem : i ∈ trail a l x ↔ l ≤ i ∧ i ∈ visible a x := by
  change i ∈ (interval l x).filter (stays a x) ↔
    l ≤ i ∧ i ∈ (List.range x).filter (stays a x)
  simp only [List.mem_filter,interval_mem,List.mem_range,and_assoc]

theorem Opening.split_vis (q : Opening a r l) (e : l ≤ x) (h : x < a.length) :
    BLBMS.visible a x = BLBMS.visible a r ++ r :: trail a l x := by
  have p := q.visible e h
  have k := q.beginLt
  apply Asc.congr (asc_vis _ _)
  · rw [Asc,List.pairwise_append,List.pairwise_cons]
    refine ⟨asc_vis _ _,⟨fun y m => ?_,List.Pairwise.filter _ (asc_interval _ _)⟩,?_⟩
    · exact Nat.lt_of_lt_of_le k (trail_mem.mp m).1
    intro i u j v
    have l' := (visible_mem.mp u).1
    rcases List.mem_cons.mp v with rfl|v
    · exact l'
    have := (trail_mem.mp v).1
    omega
  intro y
  rw [List.mem_append,List.mem_cons,trail_mem]
  constructor
  · intro v
    rcases Nat.lt_or_ge y l with d|d
    · rcases Nat.eq_or_lt_of_le (q.old_col e h v d) with c|c
      · exact .inr (.inl c)
      exact .inl (visible_back v c (by omega))
    exact .inr (.inr ⟨d,v⟩)
  rintro (v|rfl|v)
  · exact visible_trans v p
  · exact p
  exact v.2

theorem interval_map (l x d : Nat) :
    interval (l+d) (x+d) = (interval l x).map (·+d) := by
  unfold interval
  apply List.ext_getElem
  · simp; omega
  intro i a b
  simp; omega

/-- A copy made with a uniform shift in indices and depths. The
prefix through the root can change independently. -/
structure Mount (a b : Graph) (r l t d e : Nat) : Prop where
  source : Opening a r l
  target : Opening b t (l+d)
  len : b.length = a.length + d
  base : (cell b t).depth = (cell a r).depth + e
  depth : ∀ ⦃x⦄, l ≤ x → x < a.length →
    (cell b (x+d)).depth = (cell a x).depth + e

variable {e f : Nat}

theorem Mount.even (m : Mount a b r l t d e) : e % 2 = 0 := by
  have p := m.target.col.kind
  have u := m.source.col.kind
  simp [Cell.column,m.base] at p u
  omega

theorem Mount.bound (m : Mount a b r l t d e) (u : i < a.length) : i+d < b.length := by
  rw [m.len]; omega

theorem Mount.late (m : Mount a b r l t d e) {j : Nat} (u : l+d ≤ j) (v : j < b.length) :
    ∃ i, l ≤ i ∧ i < a.length ∧ j = i+d := by
  have := m.len
  exact ⟨j-d,by omega,by omega,by omega⟩

theorem Mount.kind (m : Mount a b r l t d e) (p : l ≤ i) (q : i < a.length) :
    (cell b (i+d)).column = (cell a i).column := by
  have := m.even
  apply Bool.eq_iff_iff.mpr
  simp [Cell.column,m.depth p q]
  omega

theorem Mount.col (m : Mount a b r l t d e) (p : l ≤ i) (q : IsCol a i) :
    IsCol b (i+d) := ⟨m.bound q.bound,(m.kind p q.bound).trans q.kind⟩

theorem Mount.head (m : Mount a b r l t d e) (p : l ≤ i) (q : IsHead a i) :
    IsHead b (i+d) := ⟨m.bound q.bound,(m.kind p q.bound).trans q.kind⟩

theorem Mount.visible (m : Mount a b r l t d e) (u : l ≤ i) (k : x < a.length) :
    i+d ∈ BLBMS.visible b (x+d) ↔ i ∈ BLBMS.visible a x := by
  rw [visible_mem,visible_mem,Nat.add_lt_add_iff_right]
  apply and_congr_right
  intro p
  have w := Nat.lt_trans p k
  rw [m.kind u w,m.depth u w]
  apply and_congr_right
  intro _
  constructor
  · intro h j v s
    have z := h (j+d) (by omega) (by omega)
    rw [m.depth (by omega) (by omega)] at z
    omega
  intro h j v s
  obtain ⟨j,p',q',rfl⟩ := m.late (by omega : l+d ≤ j) (Nat.lt_of_le_of_lt s (m.bound k))
  rw [m.depth p' q']
  exact Nat.add_le_add_right (h j (by omega) (by omega)) _

theorem Mount.trail (m : Mount a b r l t d e) (k : x < a.length) :
    BLBMS.trail b (l+d) (x+d) = (BLBMS.trail a l x).map (·+d) := by
  apply Asc.congr (List.Pairwise.filter _ (asc_interval _ _))
    (show Asc ((BLBMS.trail a l x).map (·+d)) from by
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun v => Nat.add_lt_add_right v d)
        (List.Pairwise.filter _ (asc_interval _ _)))
  intro j
  change j ∈ BLBMS.trail b (l+d) (x+d) ↔ _
  rw [List.mem_map,trail_mem]
  constructor
  · rintro ⟨h,g⟩
    obtain ⟨j,p,_,rfl⟩ := m.late h (Nat.lt_trans (visible_mem.mp g).1 (m.bound k))
    exact ⟨j,trail_mem.mpr ⟨p,(m.visible p k).mp g⟩,rfl⟩
  rintro ⟨i,w,rfl⟩
  obtain ⟨p,h⟩ := trail_mem.mp w
  exact ⟨by omega,(m.visible p k).mpr h⟩

theorem Mount.height (m : Mount a b r l t d e) (p : l ≤ x) (h : x < a.length)
    (w : BLBMS.height b t = BLBMS.height a r + f) :
    BLBMS.height b (x+d) = BLBMS.height a x + f := by
  unfold BLBMS.height at *
  rw [m.target.split_vis (Nat.add_le_add_right p d) (m.bound h),
    m.source.split_vis p h, m.trail h]
  simp only [List.length_append,List.length_cons,List.length_map]
  omega

theorem Mount.gap (m : Mount a b r l t d e) (p : l ≤ i) (g : Within a i j) :
    Within b (i+d) (j+d) := by
  have h := g.1
  have k := g.bound
  refine ⟨by omega,(past_spec (by omega) (m.bound k)).mpr ?_⟩
  intro z u v
  obtain ⟨z,w,f,rfl⟩ := m.late (by omega : l+d ≤ z) (Nat.lt_of_le_of_lt v (m.bound k))
  rw [m.depth p (by omega),m.depth w f]
  have := (g.right (by omega : i < z) (by omega)).depth
  omega

theorem Mount.past (m : Mount a b r l t d e) (p : l ≤ i) (h : i < a.length) :
    BLBMS.past b (i+d) = BLBMS.past a i + d := by
  have v := past_gt h
  apply Nat.le_antisymm
  · rcases Nat.eq_or_lt_of_le (past_le a i) with e'|e'
    · rw [e',← m.len]; exact past_le _ _
    apply past_min (by omega) (m.bound e')
    rw [m.depth (by omega) e',m.depth p h]
    exact Nat.add_le_add_right (past_depth e') _
  apply Nat.le_of_not_lt
  intro e'
  have L := m.len
  have := past_le a i
  have k := past_gt (m.bound h)
  obtain ⟨j,u,q,w⟩ := m.late (by omega : l+d ≤ BLBMS.past b (i+d)) (by omega)
  have z : Within a i j := ⟨by omega,by omega⟩
  have := (m.gap p z).2
  omega

theorem Mount.heads (m : Mount a b r l t d e) (p : l ≤ i) (u : l ≤ j)
    (h : i < a.length) (k : j < a.length) :
    j+d ∈ BLBMS.heads b (i+d) ↔ j ∈ BLBMS.heads a i := by
  rw [head_spec,head_spec,Within,Within,m.past p h,m.depth p h,m.depth u k]
  omega

end BLBMS
