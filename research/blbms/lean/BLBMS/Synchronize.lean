import BLBMS.Cut

namespace BLBMS
set_option autoImplicit false

theorem disagrees_append {a s : Graph} {i : Nat} (h : i < a.length) :
    disagrees (a ++ s) i = disagrees a i := by
  unfold disagrees
  rw [List.take_append_of_le_length h]

theorem request_append {a s : Graph} {i : Nat} (h : i < a.length) :
    request (a ++ s) i = request a i := by
  unfold request
  rw [List.take_append_of_le_length h]

theorem mismatch_lt {a : Graph} {i : Nat} (h : mismatch a = some i) : i < a.length :=
  List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem mismatch_none {a : Graph} :
    mismatch a = none ↔ ∀ i, i < a.length → ¬disagrees a i := by
  simp [mismatch]

theorem mismatch_spec {a : Graph} {i : Nat} :
    mismatch a = some i ↔
      disagrees a i ∧ i < a.length ∧ ∀ j, j < i → ¬disagrees a j := by
  simp only [mismatch,List.find?_eq_some_iff_getElem,List.length_range,
     List.getElem_range,Bool.not_eq_true']
  constructor
  · rintro ⟨h,k,l,rfl,p⟩
    exact ⟨h,l,by simpa using p⟩
  · rintro ⟨h,l,p⟩
    exact ⟨h,i,l,rfl,by simpa using p⟩

theorem mismatch_append {a : Graph} (s : Graph) {i : Nat} (h : mismatch a = some i) :
    mismatch (a ++ s) = some i := by
  obtain ⟨d,l,e⟩ := mismatch_spec.mp h
  apply mismatch_spec.mpr
  refine ⟨by rw [disagrees_append l]; exact d,by simp; omega,?_⟩
  intro j hj
  rw [disagrees_append (Nat.lt_trans hj l)]
  exact e j hj

theorem no_mismatch {a : Graph} : check a = .done ↔ mismatch a = none := by
  unfold check
  cases mismatch a <;> simp
  split <;> simp

theorem Fill.place_append (f : Fill) (s : Graph) {a : Graph} (h : f.i ≤ a.length) :
    f.place (a ++ s) = f.place a ++ s.map (bump f.i f.width) := by
  simp only [place, List.take_append_of_le_length h, List.drop_append_of_le_length h,
    List.map_append, List.append_assoc]

theorem Fill.place_prefix (f : Fill) {a b : Graph} (h : a <+: b) (l : a.length ≤ f.i) :
    a <+: f.place b := by
  obtain ⟨s,rfl⟩ := h
  have q : a = ((a ++ s).take f.i).take a.length := by
    rw [List.take_take,Nat.min_eq_left l]; simp
  have p := List.take_prefix a.length ((a ++ s).take f.i)
  rw [← q] at p
  exact p.trans ⟨_,rfl⟩

theorem check_insert {a b : Graph} (h : check a = .insert b) :
    ∃ i, mismatch a = some i ∧ (request a i).allowed ∧ b = (request a i).place a := by
  unfold check at h
  split at h
  · contradiction
  · rename_i i e
    dsimp only at h
    split at h
    · cases h; exact ⟨i,e,by assumption,rfl⟩
    · contradiction

theorem Complete.cases {a c : Graph} (p : Complete a c) :
    (check a = .done ∧ a = c) ∨ ∃ b, check a = .insert b ∧ Complete b c := by
  obtain ⟨n,h⟩ := p
  cases n with
  | zero =>
    simp only [complete] at h
    split at h
    · cases h; exact .inl ⟨by assumption,rfl⟩
    · contradiction
  | succ n =>
    simp only [complete] at h
    split at h
    · cases h; exact .inl ⟨by assumption,rfl⟩
    · rename_i b e; exact .inr ⟨b,e,n,h⟩
    · contradiction

theorem check_preserves {a b c : Graph} (h : check a = .done) (p : a <+: b)
    (q : check b = .insert c) : a <+: c := by
  obtain ⟨i,e,_,rfl⟩ := check_insert q
  apply Fill.place_prefix _ p
  change a.length ≤ i
  obtain ⟨s,rfl⟩ := p
  apply Nat.le_of_not_lt
  intro l
  have d := (mismatch_spec.mp e).1
  rw [disagrees_append l] at d
  exact mismatch_none.mp (no_mismatch.mp h) _ l d

theorem Complete.preserves {a b c : Graph} (q : Complete b c)
    (h : check a = .done) (p : a <+: b) : a <+: c := by
  obtain ⟨n,u⟩ := q
  induction n generalizing b with
  | zero =>
    simp only [complete] at u
    split at u
    · cases u; exact p
    · contradiction
  | succ n ih =>
    simp only [complete] at u
    split at u
    · cases u; exact p
    · exact ih (check_preserves h p (by assumption)) u
    · contradiction

/-- Any successful completion also completes every initial fragment.
The initial fragment need not itself be a previously reachable graph. -/
theorem Complete.restrict {a b c : Graph} (q : Complete b c) (p : a <+: b) :
    ∃ d, Complete a d ∧ d <+: c := by
  obtain ⟨n,u⟩ := q
  induction n generalizing a b with
  | zero =>
    simp only [complete] at u
    split at u
    · rename_i e
      cases u
      have l : check a = .done := by
        apply no_mismatch.mpr
        obtain ⟨s,rfl⟩ := p
        cases h : mismatch a with
        | none => rfl
        | some i =>
          have := no_mismatch.mp e
          rw [mismatch_append s h] at this
          contradiction
      exact ⟨a,.of_done l,p⟩
    · contradiction
  | succ n ih =>
    cases h : mismatch a with
    | none =>
      have f := no_mismatch.mpr h
      exact ⟨a,.of_done f,Complete.preserves ⟨_,u⟩ f p⟩
    | some i =>
      obtain ⟨s,rfl⟩ := p
      have l := mismatch_lt h
      have e := mismatch_append s h
      have r : request (a ++ s) i = request a i := request_append l
      cases w : (request a i).allowed with
      | false => simp [complete,check,e,r,w] at u
      | true =>
        have t : check a = .insert ((request a i).place a) := by simp [check,h,w]
        have t' : check (a ++ s) = .insert ((request a i).place (a ++ s)) := by
          simp [check,e,r,w]
        simp only [complete,t'] at u
        rw [Fill.place_append _ s (show (request a i).i ≤ a.length from Nat.le_of_lt l)] at u
        obtain ⟨d,j,k⟩ := ih (a:=(request a i).place a) ⟨_,rfl⟩ u
        exact ⟨d,.of_insert t j,k⟩

theorem Complete.prefix {a b c d : Graph} (h : Complete a b) (k : Complete c d)
    (p : a <+: c) : b <+: d := by
  obtain ⟨u,f,g⟩ := k.restrict p
  rw [h.unique f]
  exact g

/-- Nested fundamental sequences, with normalization, on the actual
unbounded step relation. No termination or well-formedness hypothesis. -/
theorem Next.nested {a b c : Graph} {n m : Nat} (h : Next a n b)
    (k : Next a m c) (l : n ≤ m) : Prefix b c := by
  obtain ⟨_,x,u,rfl⟩ := h
  obtain ⟨_,y,v,rfl⟩ := k
  exact Prefix.of_list (u.prefix v (raw_nested _ l))

end BLBMS
