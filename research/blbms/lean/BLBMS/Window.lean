import BLBMS.Counting
/-! Agreement of the two lexical fields on a finite prefix. This
argument is independent of the star bits and the fixed references. -/
namespace BLBMS
set_option autoImplicit false

structure Window (a b : Graph) (n : Nat) : Prop where
  left : n ≤ a.length
  right : n ≤ b.length
  depth : ∀ ⦃i⦄, i < n → (cell a i).depth = (cell b i).depth
  addr : ∀ ⦃i⦄, i < n → (cell a i).addr = (cell b i).addr

variable {a b c : Graph} {n i j r t x y : Nat}

theorem Window.symm (p : Window a b n) : Window b a n :=
  ⟨p.right,p.left,fun _ h => (p.depth h).symm,fun _ h => (p.addr h).symm⟩

theorem Window.down (p : Window a b n) (h : i ≤ n) : Window a b i :=
  ⟨Nat.le_trans h p.left,Nat.le_trans h p.right,
    fun _ l => p.depth (Nat.lt_of_lt_of_le l h),fun _ l => p.addr (Nat.lt_of_lt_of_le l h)⟩

theorem Window.of_eq (u : n ≤ a.length) (v : n ≤ b.length)
    (e : ∀ i, i < n → cell a i = cell b i) : Window a b n :=
  ⟨u,v,fun i h => congrArg Cell.depth (e i h),fun i h => congrArg Cell.addr (e i h)⟩

theorem take_cell (a : Graph) (h : i < n) : cell (a.take n) i = cell a i := by
  simp [cell,h]

theorem take_window (a : Graph) (n : Nat) : Window a (a.take n) (a.take n).length := by
  refine .of_eq (by simp; omega) (Nat.le_refl _) fun i h => ?_
  simp only [List.length_take] at h
  exact (take_cell a (by omega : i < n)).symm

theorem Window.kind (p : Window a b n) (l : i < n) :
    (cell a i).column = (cell b i).column := by rw [Cell.column,p.depth l,Cell.column]

theorem Window.col (p : Window a b n) (l : i < n) (h : IsCol a i) : IsCol b i :=
  ⟨Nat.lt_of_lt_of_le l p.right,(p.kind l).symm.trans h.kind⟩

theorem Window.head (p : Window a b n) (l : i < n) (h : IsHead a i) : IsHead b i :=
  ⟨Nat.lt_of_lt_of_le l p.right,(p.kind l).symm.trans h.kind⟩

theorem Window.own (p : Window a b n) (l : i < n) : owner a i = owner b i := by
  unfold owner
  rw [p.depth l]
  have u : ∀ f : List Nat, (∀ k ∈ f, k < n) →
      f.find? (fun j => (cell a j).depth < (cell b i).depth) =
      f.find? (fun j => (cell b j).depth < (cell b i).depth) := by
    intro f
    induction f with
    | nil => intros; rfl
    | cons k s ih =>
      intro v
      rw [List.find?_cons,List.find?_cons,p.depth (v k (.head _)),
        ih (fun y e => v y (.tail _ e))]
  rw [u _ (by simpa using (fun k (h : k < i) => Nat.lt_trans h l))]

theorem Window.vis (p : Window a b n) (l : t < n) : visible a t = visible b t := by
  apply Asc.congr (List.Pairwise.filter _ List.pairwise_lt_range)
    (List.Pairwise.filter _ List.pairwise_lt_range)
  intro r
  change r ∈ visible a t ↔ r ∈ visible b t
  rw [visible_mem,visible_mem]
  by_cases q : r < t
  · have u := Nat.lt_trans q l
    rw [p.kind u,p.depth u]
    exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
      imp_congr_right fun _ => imp_congr_right fun w => by rw [p.depth (Nat.lt_of_le_of_lt w l)]
  simp [q]

theorem Window.root (p : Window a b n) (l : i < n) : parent a i = parent b i := by
  rw [parent,parent,p.addr l,p.vis (Nat.lt_of_le_of_lt (owner_le a i) l),p.own l]

theorem Window.within (p : Window a b n) (l : j < n) :
    Within a i j ↔ Within b i j := by
  unfold Within
  apply and_congr_right
  intro e
  rw [past_spec e (Nat.lt_of_lt_of_le l p.left),past_spec e (Nat.lt_of_lt_of_le l p.right),
    p.depth (Nat.lt_trans e l)]
  exact forall_congr' fun k => imp_congr_right fun _ => imp_congr_right fun w => by
    rw [p.depth (Nat.lt_of_le_of_lt w l)]

theorem Window.before (p : Window a b n) (l : i < n) (h : past a i ≤ j)
    (q : j < n) : past b i ≤ j := by
  apply Nat.le_of_not_lt
  intro k
  have l' := Nat.lt_of_lt_of_le (past_gt (Nat.lt_of_lt_of_le l p.left)) h
  exact Nat.not_lt_of_ge h ((p.within q).mpr ⟨l',k⟩).2

theorem Window.past_eq (p : Window a b n) (l : past a i < n) : past a i = past b i := by
  have h : i < n := by
    by_cases e : i < a.length
    · exact Nat.lt_trans (past_gt e) l
    have u : past a i = a.length := by simp [past,interval,show a.length-(i+1) = 0 by omega]
    have := p.left; omega
  have u := p.before h (Nat.le_refl _) l
  exact Nat.le_antisymm (p.symm.before h (Nat.le_refl _) (Nat.lt_of_le_of_lt u l)) u

theorem head_spec : x ∈ heads a t ↔ Within a t x ∧
    (cell a x).depth = (cell a t).depth + 1 := by
  simp only [heads,List.mem_filter,interval_mem,beq_iff_eq,Within,Nat.succ_le_iff]

theorem Window.mem (p : Window a b n) (l : x < n) : x ∈ heads a t ↔ x ∈ heads b t := by
  rw [head_spec,head_spec,p.within l,p.depth l]
  exact and_congr_right fun u => by rw [p.depth (Nat.lt_trans u.1 l)]

theorem Window.slot (p : Window a b n) (l : x < n) (s : Slot a t x) : Slot b t x := by
  have u : t < n := s.site_eq ▸ Nat.lt_of_le_of_lt (site_le a x) l
  exact ⟨p.col u s.col,s.position.imp_right (p.mem l).mp⟩

theorem Window.whole (p : Window a b n) (l : past a t < n) :
    heads a t = heads b t := by
  apply Asc.congr (asc_heads _ _) (asc_heads _ _)
  intro i
  by_cases h : i < n
  · exact p.mem h
  have z := p.past_eq l
  exact iff_of_false (fun e => h (Nat.lt_trans (head_within e).2 l))
    (fun e => h (Nat.lt_trans (head_within e).2 (by omega)))

theorem Window.rank_head (p : Window a b n) (l : i < n) (h : i ∈ heads a r) :
    rank a r i = rank b r i := by
  rw [rank,rank,(asc_heads _ _).count h,(asc_heads _ _).count ((p.mem l).mp h)]
  congr 1
  apply Asc.congr (List.Pairwise.filter _ (asc_heads _ _)) (List.Pairwise.filter _ (asc_heads _ _))
  intro j
  simp only [List.mem_filter,decide_eq_true_eq]
  by_cases e : j < i
  · rw [p.mem (Nat.lt_trans e l)]
  simp [e]

theorem Window.scoped (p : Window a b b.length) (s : inScope a) : inScope b := by
  simp only [inScope,List.all_eq_true,List.mem_range,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  intro i l
  have u := Nat.lt_of_le_of_lt (owner_le a i) l
  have g := scope_at s (Nat.lt_of_lt_of_le l p.left)
  rw [p.kind l,p.addr l,p.depth l,p.depth u,p.vis u,p.own l] at g
  exact g

end BLBMS
