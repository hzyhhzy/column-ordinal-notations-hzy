import BLBMS.Reinspect

/-! Direct verification of every top instance, including the empty
column preceding the first column with a head. -/
namespace BLBMS
set_option autoImplicit false

theorem counted_from_direct {a : Graph} (s : Coherent a) {n : Nat}
    (p : ∀ ⦃i⦄, i < n → IsHead a i →
      countAt a (parent a i) (owner a i) i = rank a (parent a i) (dest a i)) :
    Processed a n := by
  induction n with
  | zero => intro t x _ _ k; omega
  | succ n ih =>
    intro t x e m k
    have u := ih fun _ h => p (Nat.lt_succ_of_lt h)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with rfl|l
    · apply u.here s e m
      rw [← owner_equal m]
      exact p k (e.head m)
    exact u e m l

theorem first_rank {a : Graph} {x r : Nat} (q : Slot a r x)
    (p : ∀ z ∈ heads a r, ¬slotLt r z x) : rank a r x = 0 := by
  rcases q.position with e|e
  · subst x
    rw [rank_end]
    apply List.length_eq_zero_iff.mpr
    cases h : heads a r with
    | nil => rfl
    | cons z s =>
      have u : z ∈ heads a r := h.symm ▸ List.Mem.head _
      exact (p z u ⟨(Nat.ne_of_lt (head_mem u).1).symm,.inl rfl⟩).elim
  rw [rank,(asc_heads _ _).count e]
  apply List.length_eq_zero_iff.mpr
  exact List.filter_eq_nil_iff.mpr fun j u v =>
    p j u ⟨(Nat.ne_of_lt (head_mem u).1).symm,.inr (of_decide_eq_true v)⟩

namespace Seed

variable {n i j k t x y : Nat}

def atCol (k : Nat) := 2*k-1

@[simp] theorem at_succ (k : Nat) : atCol (k+1) = 2*k+1 := by unfold atCol; omega
@[simp] theorem at_zero : atCol 0 = 0 := rfl

@[simp] theorem cell_zero (n : Nat) : cell (seed n) 0 = col 0 := rfl

theorem pair (l : k < n) :
    cell (seed n) (2*k+1) = col (2*k) ∧
    cell (seed n) (2*k+2) = head (2*k+1) k false (2*k) := by
  obtain ⟨s,h⟩ := seed_prefix (show k+1 ≤ n from l)
  rw [← h,seed_succ,List.append_assoc]
  have e := seed_length k
  have a := (Front.cell_eq (a := seed k ++ [col (2*k),head (2*k+1) k false (2*k)] ++ s)
    (p := seed k) (z := col (2*k)) ⟨head (2*k+1) k false (2*k)::s,by simp⟩)
  constructor
  · rw [← e]
    simpa [List.append_assoc] using a
  change cell _ (2*k+1+1) = _
  rw [← e,cell,List.getElem?_append_right (by omega)]
  simp

theorem indices (l : i < (seed n).length) :
    i = 0 ∨ ∃ k, k < n ∧ (i = 2*k+1 ∨ i = 2*k+2) := by
  rw [seed_length] at l
  by_cases p : i = 0
  · exact .inl p
  exact .inr ⟨(i-1)/2,by omega,by omega⟩

theorem depth (l : i < (seed n).length) : (cell (seed n) i).depth = i-1 := by
  rcases indices l with rfl|⟨k,m,rfl|rfl⟩
  · rfl
  · rw [(pair m).1]; simp [col]
  rw [(pair m).2]; simp [head]

theorem own (l : i < (seed n).length) (m : 1 < i) : owner (seed n) i = i-1 := by
  have v := owner_lt (a := seed n) (show 0 < i by omega)
  apply Nat.le_antisymm (by omega)
  apply Nat.le_of_not_gt
  intro h
  have g := owner_gap h (by omega : i-1 < i)
  rw [depth l,depth (by omega : i-1 < (seed n).length)] at g
  omega

theorem is_col (l : k ≤ n) : IsCol (seed n) (atCol k) := by
  cases k with
  | zero => exact ⟨by simp,rfl⟩
  | succ k =>
    rw [at_succ]
    refine ⟨by simp; omega,?_⟩
    rw [(pair l).1]
    simp [Cell.column,col]

theorem head_iff (e : IsHead (seed n) i) :
    ∃ k, k < n ∧ i = 2*k+2 := by
  rcases indices e.bound with rfl|⟨k,l,rfl|rfl⟩
  · exact (e.not_col (is_col (Nat.zero_le n))).elim
  · exact (e.not_col (by simpa using is_col l)).elim
  exact ⟨_,l,rfl⟩

theorem vis_mem (l : t < (seed n).length) :
    i ∈ visible (seed n) t ↔ i < t ∧ (cell (seed n) i).column := by
  rw [visible_mem]
  refine ⟨fun u => ⟨u.1,u.2.1⟩,?_⟩
  rintro ⟨p,k⟩
  refine ⟨p,k,fun j h q => ?_⟩
  rw [depth (by omega : i < (seed n).length),depth (by omega : j < (seed n).length)]
  omega

theorem prior_col (l : i + 1 ≤ n) : atCol i ∈ visible (seed n) (atCol (i+1)) := by
  rw [vis_mem (is_col l).bound]
  exact ⟨by unfold atCol; omega,(is_col (Nat.le_of_succ_le l)).kind⟩

theorem vis (l : i ≤ n) : (visible (seed n) (atCol i)).length = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨s,w⟩ := visible_split (prior_col l)
    rw [w,List.length_append,ih (Nat.le_of_succ_le l)]
    suffices s = [] by rw [this]; simp
    cases s with
    | nil => rfl
    | cons z s =>
      have e : z ∈ visible (seed n) (atCol (i+1)) := by rw [w]; simp
      have d := (visible_mem.mp e).1
      have c := (visible_mem.mp e).2.1
      have a : atCol i < z := by
        have G : Asc (visible (seed n) (atCol (i+1))) :=
          List.Pairwise.filter _ List.pairwise_lt_range
        rw [w] at G
        exact (List.pairwise_cons.mp (List.pairwise_append.mp G).2.1).1 _ (.head _)
      unfold atCol at d a
      have f := depth (Nat.lt_trans d (is_col l).bound)
      unfold Cell.column at c
      simp [f] at c
      omega

theorem scope (n : Nat) : inScope (seed n) := by
  simp only [inScope,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  intro i u
  constructor
  · rw [depth u]
    by_cases e : i ≤ 1
    · left; omega
    rw [own u (by omega),depth (by omega : i-1 < (seed n).length)]
    omega
  rcases vertex u with h|h
  · exact .inl h.kind
  obtain ⟨k,l,rfl⟩ := head_iff h
  right
  rw [own u (by omega),(pair l).2,show 2*k+2-1 = atCol (k+1) by simp,vis l]
  exact Nat.lt_succ_self k

theorem parent_of (l : k < n) : parent (seed n) (2*k+2) = atCol k := by
  apply parent_eq
  · rw [own (by simp; omega) (by omega),show 2*k+2-1 = atCol (k+1) by simp]
    exact prior_col l
  rw [(pair l).2,vis (Nat.le_of_lt l)]
  rfl

theorem unique (e : x ∈ heads (seed n) t) : t ≠ 0 ∧ x = t+1 := by
  have g := (head_mem e).2.2
  have v := (head_mem e).1
  have w := (head_within e).bound
  have h : t ≠ 0 := by
    intro d
    subst t
    have p := (head_mem e).2.1
    have m : 0 < n := by rw [seed_length] at w; omega
    have K : past (seed n) 0 ≤ 1 := past_min (by omega) (by simp; omega)
      (by rw [depth (by simp; omega : 1 < (seed n).length)]; exact Nat.le_refl 0)
    omega
  rw [depth w,depth (Nat.lt_trans v w)] at g
  exact ⟨h,by omega⟩

theorem target (e : IsHead (seed n) i) :
    Slot (seed n) (parent (seed n) i) (dest (seed n) i) := by
  obtain ⟨k,l,rfl⟩ := head_iff e
  rw [parent_of l,dest,(pair l).2]
  refine ⟨is_col (Nat.le_of_lt l),?_⟩
  cases k with
  | zero => exact .inl rfl
  | succ k =>
    right
    have u : IsHead (seed n) (2*k+2) := by
      refine ⟨by simp; omega,?_⟩
      rw [(pair (by omega : k < n)).2]
      simp [Cell.column,head]
    have a := u.at_owner (scope n)
    rw [own u.bound (by omega)] at a
    change 2*(k+1) ∈ heads (seed n) (atCol (k+1))
    rwa [show 2*(k+1) = 2*k+2 by omega,at_succ,← show 2*k+2-1=2*k+1 by omega]

theorem coherent (n : Nat) : Coherent (seed n) := by
  refine ⟨⟨scope n,?_,?_⟩,?_⟩
  · intro i h
    rcases indices h.bound with rfl|⟨k,l,rfl|rfl⟩
    · rfl
    · rw [(pair l).1]; rfl
    have d := h.kind
    rw [(pair l).2] at d
    simp [Cell.column,head] at d
  · intro i e
    refine ⟨target e,?_,?_,?_⟩ <;> obtain ⟨k,l,rfl⟩ := head_iff e
    · rw [own e.bound (by omega),dest,(pair l).2]
      simp [head]
    · rw [own e.bound (by omega),dest,(pair l).2,parent_of l]
      simp only [head,atCol]
      intro h
      have u : k = 0 := by omega
      subst k
      exact past_min (by decide) (by simp; omega)
        (by rw [depth (by simp; omega : 1 < (seed n).length)]; exact Nat.le_refl 0)
    simp [marked,(pair l).2,head]
  intro t x y _ e
  have := (unique e.1).2
  have := (unique e.2.1).2
  have := e.2.2.1
  omega

theorem finished (n : Nat) : Finished (seed n) := by
  refine ⟨coherent n,(processed_iff (coherent n)).mpr (counted_from_direct (coherent n) ?_)⟩
  intro i _ h
  have u := h.at_owner (scope n)
  have y := (unique u).2
  rw [first_rank (target h) (by
    intro z p k
    have w := unique p
    obtain ⟨g,l,rfl⟩ := head_iff h
    rw [parent_of l] at w
    rw [parent_of l,dest,(pair l).2] at k
    simp only [slotLt,head,atCol] at k w
    omega)]
  apply List.length_eq_zero_iff.mpr
  apply List.filter_eq_nil_iff.mpr
  intro z e d
  have g := of_decide_eq_true (Bool.and_eq_true_iff.mp d).1
  have := (unique e).2
  omega

end Seed
end BLBMS
