import BLBMS.Inspect

namespace BLBMS
set_option autoImplicit false

theorem owner_le (a : Graph) (i : Nat) : owner a i ≤ i := by
  unfold owner
  cases e : (List.range i).reverse.find? (fun j => decide ((cell a j).depth < (cell a i).depth)) with
  | none => exact Nat.zero_le _
  | some j =>
    have h := List.mem_of_find?_eq_some e
    simp at h
    exact Nat.le_of_lt h

theorem owner_lt {a : Graph} {i : Nat} (p : 0 < i) : owner a i < i := by
  unfold owner
  cases e : (List.range i).reverse.find? (fun j => decide ((cell a j).depth < (cell a i).depth)) with
  | none => exact p
  | some j =>
    have h := List.mem_of_find?_eq_some e
    simpa using h

theorem take_part (a : Graph) {i j : Nat} (l : i ≤ j) :
    a.take i ++ part a i j = a.take j := by
  unfold part
  rw [←List.take_add, Nat.add_sub_of_le l]

@[simp] theorem Ordinary.move_zero (o : Ordinary) : o.move 0 = id := by
  funext z; rfl

theorem Ordinary.pending_zero (o : Ordinary) (h : o.t ≤ o.v) :
    o.pending 0 = o.a.take o.v := by
  simp [pending,left,take_part _ h]

theorem Special.first (s : Special) (h : s.e ≤ s.v) :
    s.copies 1 = s.a.take s.v := by
  have e : s.block 0 = part s.a s.e s.v := by
    apply List.ext_getElem <;> simp [block]
  rw [copies_succ,e]
  simp [copies, take_part _ h]

theorem Special.has_first (s : Special) (h : s.e ≤ s.v) {k : Nat} (p : 0 < k) :
    s.a.take s.v <+: s.copies k := by
  rw [←s.first h]
  change 1 ≤ k at p
  induction p with
  | refl => exact List.prefix_rfl
  | @step j _ ih => rw [copies_succ s j]; exact ih.trans ⟨_,rfl⟩

theorem ordinary_retains (a : Graph) (k : Nat) :
    a.take (a.length-1) <+: (ordinaryData a).raw (k+1) := by
  let o := ordinaryData a
  have eq : a.take (a.length-1) = o.pending 0 :=
    (o.pending_zero (owner_le a _)).symm
  rw [eq]
  have d : o.pending 0 <+: o.raw (0+1) := by rw [Ordinary.raw_succ]; exact ⟨_,rfl⟩
  exact d.trans (o.nested (by omega))

/-- This dichotomy precedes any use of the goal invariant. -/
theorem raw_shape (a : Graph) (n : Nat) :
    (∃ k, k ≤ a.length-1 ∧ rawFS a n = a.take k) ∨
      a.take (a.length-1) <+: rawFS a n := by
  unfold rawFS
  dsimp only
  split
  · exact .inl ⟨_,Nat.le_refl _,rfl⟩
  split
  · unfold Special.raw
    cases e : n+(specialData a).extra with
    | zero =>
      exact .inl ⟨(specialData a).e,owner_le _ _,by simp [Special.copies, specialData]⟩
    | succ j =>
      exact .inr ((specialData a).has_first (owner_le _ _) (Nat.succ_pos _))
  · cases n with
    | zero => exact .inl ⟨(ordinaryData a).t,owner_le _ _,by rw [Ordinary.raw_zero]; rfl⟩
    | succ k => exact .inr (ordinary_retains a k)

theorem Next.straddles {a b : Graph} {n : Nat} (e : Next a n b) : Straddles a b := by
  obtain ⟨_,x,u,rfl⟩ := e
  rcases raw_shape (normalize a) n with ⟨k,_,t⟩|p
  · rw [t] at u
    rw [u.unique (Complete.of_done (take_normalize_done a k))]
    exact .inl ⟨k,(cut_normalize a k).symm⟩
  rw [length_normalize] at p
  have f := u.preserves (take_normalize_done _ _) p
  have d := Prefix.of_list f
  change Prefix (cut _ (normalize _)) _ at d
  rw [cut_normalize] at d
  exact .inr d

theorem step_straddles {a b : Graph} (e : Step b a) : Straddles a b := by
  obtain ⟨_,h⟩ := e
  exact h.straddles

theorem intro_localLaw (h : ∀ {a b}, InTree a → Step b a → Less b a) : LocalLaw :=
  fun p e => ⟨h p e,step_straddles e⟩

end BLBMS
