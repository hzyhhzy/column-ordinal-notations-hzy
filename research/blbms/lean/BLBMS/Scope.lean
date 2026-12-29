import BLBMS.Front

namespace BLBMS
set_option autoImplicit false

variable {a : Graph} {i j k r t q : Nat}

theorem interval_mem : i ∈ interval j k ↔ j ≤ i ∧ i < k := by
  simp [interval]
  omega

theorem visible_mem : r ∈ visible a t ↔
    r < t ∧ (cell a r).column ∧
      ∀ j, r < j → j ≤ t → (cell a r).depth ≤ (cell a j).depth := by
  simp only [visible,List.mem_filter,List.mem_range,Bool.and_eq_true,List.all_eq_true,
    interval_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨h,e,d⟩
    exact ⟨h,e,fun j u v => d j ⟨by omega,by omega⟩⟩
  · rintro ⟨h,e,d⟩
    exact ⟨h,e,fun j ⟨u,v⟩ => d j (by omega) (by omega)⟩

def stays (a : Graph) (t i : Nat) : Bool :=
  (cell a i).column && (interval (i+1) (t+1)).all fun j =>
      (cell a i).depth ≤ (cell a j).depth

theorem stays_eq (h : r ∈ visible a t) (w : i < r) : stays a t i = stays a r i := by
  obtain ⟨l,_,d⟩ := visible_mem.mp h
  apply Bool.eq_iff_iff.mpr
  simp only [stays,Bool.and_eq_true,List.all_eq_true,interval_mem,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · exact fun m j ⟨u,v⟩ => m j ⟨u,by omega⟩
  · intro m j e
    by_cases z : j ≤ r
    · exact m j ⟨e.1,by omega⟩
    · exact Nat.le_trans (m r ⟨w,by omega⟩) (d j (by omega) (by omega))

theorem visible_split (h : r ∈ visible a t) :
    ∃ s, visible a t = visible a r ++ r :: s := by
  obtain ⟨l,_,_⟩ := visible_mem.mp h
  have c : stays a t r = true := (List.mem_filter.mp h).2
  have m : (List.range r).filter (stays a t) = visible a r := by
    apply List.filter_congr
    intro j v
    exact stays_eq h (List.mem_range.mp v)
  have f : List.range t = List.range r ++ r :: List.range' (r+1) (t-(r+1)) := by
    conv => lhs; rw [←Nat.add_sub_of_le l,List.range_add, List.range_succ,
      ←List.range'_eq_map_range]
    simp
  change ∃ s, (List.range t).filter (stays a t) = _
  rw [f,List.filter_append,m,List.filter_cons_of_pos c]
  exact ⟨_,rfl⟩

theorem visible_rank (h : r ∈ visible a t) :
    (visible a t).idxOf r = (visible a r).length := by
  obtain ⟨s,k⟩ := visible_split h
  have u : r ∉ visible a r := fun e => Nat.lt_irrefl r (visible_mem.mp e).1
  rw [k,List.idxOf_append, if_neg u]; simp

theorem visible_number (h : i < (visible a t).length) :
    (visible a (visible a t)[i]).length = i := by
  rw [←visible_rank (List.getElem_mem h)]
  have nodup : (visible a t).Nodup := List.Pairwise.filter _ List.nodup_range
  exact List.Nodup.idxOf_getElem nodup i h

theorem scope_at (v : inScope a) (h : i < a.length) :
    ((cell a i).depth = 0 ∨ (cell a (owner a i)).depth+1 = (cell a i).depth) ∧
    ((cell a i).column ∨ (cell a i).addr < (visible a (owner a i)).length) := by
  simp only [inScope,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq] at v
  exact v i h

theorem head_scope (v : inScope a) (h : i < a.length) (u : (cell a i).column = false) :
    (cell a (owner a i)).depth + 1 = (cell a i).depth ∧
    (cell a i).addr < (visible a (owner a i)).length := by
  obtain ⟨d,q⟩ := scope_at v h
  exact ⟨d.resolve_left (by unfold Cell.column at u; simp at u; omega),
    q.resolve_left (by simp [u])⟩

theorem root_address (v : inScope a) (h : i < a.length) (u : (cell a i).column = false) :
    parent a i ∈ visible a (owner a i) ∧
    (visible a (parent a i)).length = (cell a i).addr := by
  have l := (head_scope v h u).2
  unfold parent
  rw [List.getElem?_eq_getElem l,Option.getD_some]
  exact ⟨List.getElem_mem _,visible_number l⟩

theorem past_le (a : Graph) (r : Nat) : past a r ≤ a.length := by
  unfold past
  cases e : (interval (r+1) a.length).find? (fun j => decide
      ((cell a j).depth ≤ (cell a r).depth)) with
  | none => exact Nat.le_refl _
  | some z =>
    have l := (interval_mem.mp (List.mem_of_find?_eq_some e)).2
    exact Nat.le_of_lt l

theorem past_depth (h : past a r < a.length) :
    (cell a (past a r)).depth ≤ (cell a r).depth := by
  unfold past at *
  cases e : (interval (r+1) a.length).find? (fun j => decide
      ((cell a j).depth ≤ (cell a r).depth)) with
  | none => rw [e] at h; exact False.elim (Nat.lt_irrefl _ h)
  | some z =>
    have l := List.find?_some e
    exact of_decide_eq_true l

theorem past_gap (l : r < i) (u : i < past a r) :
    (cell a r).depth < (cell a i).depth := by
  have m := Nat.lt_of_lt_of_le u (past_le a r)
  let P := fun j => decide ((cell a j).depth ≤ (cell a r).depth)
  change i < ((interval (r+1) a.length).find? P).getD a.length at u
  cases e : (interval (r+1) a.length).find? P with
  | none =>
    have n := List.find?_eq_none.mp e i (interval_mem.mpr ⟨l,m⟩)
    simp [P] at n
    exact n
  | some z =>
    rw [e] at u
    change i < z at u
    obtain ⟨_,j,hj,eq,d⟩ := List.find?_eq_some_iff_getElem.mp e
    simp [interval] at eq
    have t := d (i-(r+1)) (by omega)
    have w : r + 1 + (i - (r + 1)) = i := Nat.add_sub_of_le l
    simp [P,interval,w] at t
    exact t

theorem head_mem (h : q ∈ heads a r) :
    r < q ∧ q < past a r ∧ (cell a q).depth = (cell a r).depth + 1 := by
  simp [heads,interval_mem] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem owner_equal (h : q ∈ heads a r) : owner a q = r := by
  obtain ⟨l,u,m⟩ := head_mem h
  let p := fun j => decide ((cell a j).depth < (cell a q).depth)
  let xs := List.range' (r+1) (q-(r+1))
  have w : List.range q = List.range r ++ [r] ++ xs := by
    conv => lhs; rw [←Nat.add_sub_of_le l,List.range_add, List.range_succ,←List.range'_eq_map_range]
  have no : xs.reverse.find? p = none := by
    rw [List.find?_eq_none]
    intro j hj
    simp [xs] at hj
    have t := past_gap (i:=j) (r:=r) (a:=a) (by omega) (by omega)
    simp [p]; omega
  change ((List.range q).reverse.find? p).getD 0 = r
  have pr : p r = true := by simp [p,m]
  rw [w,List.reverse_append,List.find?_append,no]
  simp [pr]

end BLBMS
