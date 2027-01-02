import BLBMS.Shared

namespace BLBMS
set_option autoImplicit false

theorem part_join (a : Graph) {i j k : Nat} (u : i ≤ j) (v : j ≤ k) :
    part a i j ++ part a j k = part a i k := by
  have h := List.take_add (i:=j-i) (j:=k-j) (l:=a.drop i)
  rw [List.drop_drop,show i+(j-i)=j by omega,show j-i+(k-j)=k-i by omega] at h
  exact h.symm

theorem Same.forward {a b : Graph} {i : Nat} (p : a <+: b) (l : i ≤ a.length) :
    Same a b i := by
  obtain ⟨s,rfl⟩ := p
  exact (Same.leftArg _ _).down l

namespace Ordinary

variable {o : Ordinary} {k x y z j : Nat}

theorem Ready.add (h : Ready o) (k : Nat) :
    o.pending (k+1) = o.pending k ++
      (part o.a o.q o.v).map (o.move (k+1)) := by
  rw [pending_succ,right,left,← List.map_append,part_join _ h.qt (Nat.le_of_lt h.tv)]

theorem Ready.len_pending (h : Ready o) (k : Nat) :
    (o.pending k).length = o.v+k*o.width := by
  induction k with
  | zero => rw [pending_zero o (Nat.le_of_lt h.tv),show o.a.take o.v = o.proto by rfl,
      h.proto_len,Nat.zero_mul,Nat.add_zero]
  | succ k ih =>
    rw [h.add,List.length_append,ih,List.length_map,part_len _ (Nat.le_of_lt h.last.bound),
      Nat.succ_mul,width]; omega

theorem Ready.hole (h : Ready o) (k : Nat) :
    (o.pending k).length = o.q+(k+1)*o.width := by
  have := h.qt
  have := h.tv
  rw [h.len_pending,Nat.succ_mul,width]
  omega

theorem Ready.next_cell (h : Ready o) (k : Nat) (u : o.q ≤ x) (v : x < o.v) :
    cell (o.pending (k+1)) (x+(k+1)*o.width) = o.move (k+1) (cell o.a x) := by
  rw [h.add]
  exact copy_cell (h.hole k) (Nat.le_of_lt h.last.bound) u v

theorem Ready.cell_pending (h : Ready o) (k : Nat) (u : o.q ≤ x) (v : x < o.v) :
    cell (o.pending k) (x+k*o.width) = o.move k (cell o.a x) := by
  cases k with
  | zero =>
    rw [pending_zero o (Nat.le_of_lt h.tv),Nat.zero_mul,Nat.add_zero,take_cell _ v]
    rfl
  | succ => exact h.next_cell _ u v

theorem Ready.keeps (h : Ready o) (k : Nat) : Same o.a (o.pending k) o.v := by
  induction k with
  | zero =>
    rw [pending_zero o (Nat.le_of_lt h.tv)]
    exact h.prefix
  | succ k ih =>
    rw [h.add]; exact ih.trans ((Same.leftArg _ _).down ih.right)

theorem Ready.raw_len (h : Ready o) (k : Nat) : (o.raw k).length = o.target k := by
  have p := h.len_pending k
  rw [pending,left,List.length_append,List.length_map,
    part_len _ (Nat.le_of_lt h.last.bound)] at p
  have v := h.tv
  unfold target; omega

theorem Ready.raw_take (h : Ready o) (k : Nat) :
    (o.pending k).take (o.target k) = o.raw k := by
  rw [← h.raw_len,pending,List.take_left]

theorem moved_depth (o : Ordinary) (k : Nat) (w : Cell) :
    (o.move k w).depth = w.depth+k*o.dropDepth := by
  simp only [move,carry,dropDepth]
  split
  · subst k; simp
  split <;> rfl

theorem shift_early (o : Ordinary) (k : Nat) (p : x < o.r) : o.shift k x = x := by
  simp [shift,p]

theorem shift_old (o : Ordinary) (k : Nat) (p : o.r < x) (v : x < o.q) :
    o.shift (k+1) x = matchAt o.a o.r o.t o.v x + k*o.width := by
  have f : (x == o.r) = false := by simp [Nat.ne_of_gt p]
  simp [shift,Nat.not_lt.mpr (Nat.le_of_lt p),f,Nat.not_le.mpr v]

theorem shift_base (o : Ordinary) (k : Nat) : o.shift (k+1) o.r = o.target k := by
  simp [shift,target]

theorem Ready.shift_late (h : Ready o) (k : Nat) (p : o.q ≤ x) :
    o.shift (k+1) x = x+(k+1)*o.width := by
  have r := Nat.lt_of_lt_of_le h.rq p
  have f : (x == o.r) = false := by simp [Nat.ne_of_gt r]
  simp [shift,Nat.not_lt.mpr (Nat.le_of_lt r),f,p]

theorem Ready.partner (h : Ready o) (m : x ∈ heads o.a o.r) (u : x < o.q) :
    let y := matchAt o.a o.r o.t o.v x
    y ∈ heads o.a o.t ∧ y < o.v ∧ Ray o.a y o.r x true := by
  have q := Ray.direct h.form.toForm h.last
  rw [h.par] at q
  have N : slotLt o.r x (dest o.a o.v) := by
    refine ⟨(Nat.ne_of_lt (head_mem m).1).symm,?_⟩
    rcases h.alts with ⟨v,_⟩|⟨_,w,_⟩
    · exact .inl v
    exact .inr (w ▸ u)
  have K := h.form.bridge h.last ⟨h.rcol,.inr m⟩ q N
  rwa [h.own] at K

theorem Ready.prefix_partner (h : Ready o) (m : x ∈ heads o.proto o.r) (u : x < o.q) :
    let y := matchAt o.a o.r o.t o.v x
    y ∈ heads o.a o.t ∧ y < o.v ∧ Ray o.a y o.r x true :=
  h.partner ((h.prefix.key.mem (Nat.lt_trans u (Nat.lt_of_le_of_lt h.qt h.tv))).mpr m) u

theorem Ready.root_lt (h : Ready o) (u : x ∈ heads o.a o.t)
    (w : x < o.v) (q : Ray o.a x o.r z true) : z < o.q := by
  have k := Ray.direct h.form.toForm h.last
  rw [h.par] at k
  have g := (h.form.monotone ⟨h.tcol,.inr u⟩ ⟨h.tcol,.inr h.hmem⟩
    ⟨(Nat.ne_of_lt (head_mem u).1).symm,.inr w⟩ q k).2 rfl
  rcases h.alts with ⟨_,p,_⟩|⟨v,m,_⟩
  · rw [p]; exact (head_mem (q.finish.mem g.1)).2.1
  rw [m]; exact g.2.resolve_left v

/-- Information on the uncompleted unrolled chain needed at the next
copy. Earlier rays are recorded at their original endpoints. -/
structure Pending (o : Ordinary) (k : Nat) : Prop extends Ready o where
  coherent : Coherent (o.pending k)
  col : IsCol (o.pending k) (o.target k)
  terminal : past (o.pending k) (o.target k) = (o.pending k).length
  visible : o.r ∈ BLBMS.visible (o.pending k) (o.target k)
  level : height (o.pending k) (o.target k) = height o.a o.t + k*o.dropAddr
  row : ∀ ⦃x⦄, o.t < x → x < o.v →
    (x+k*o.width ∈ heads (o.pending k) (o.target k) ↔ x ∈ heads o.a o.t)
  star : ∀ ⦃x z⦄, x ∈ heads o.a o.t → x < o.v → Ray o.a x o.r z true →
    Ray (o.pending k) (x+k*o.width) o.r z true
  early : ∀ ⦃x u z w⦄, x ∈ heads o.a o.t → x < o.v → u < o.r → z < o.r →
    Ray o.a x u z w → Ray (o.pending k) (x+k*o.width) u z w

theorem Ready.begin (h : Ready o) : Pending o 0 := by
  have e := pending_zero o (Nat.le_of_lt h.tv)
  have U := h.keeps 0
  have f : o.target 0 = o.t := by simp [target]
  refine ⟨h,by rw [e]; exact h.done.toCoherent,
    by rw [f]; exact U.key.col h.tv h.tcol,?_,?_,?_,?_,?_,?_⟩
  · rw [f,e]; exact past_take _ _ _ (Nat.le_of_lt (head_mem h.hmem).2.1)
  · rw [f,←U.key.vis h.tv]; exact h.vis
  · rw [f,height,←U.key.vis h.tv]; simp [height]
  · intro x _ v; simp [f,← U.key.mem v]
  · intro x z _ v p; simp; exact U.ray h.form.toForm p v
  intro x u z w _ v _ _ p; simp; exact U.ray h.form.toForm p v

end Ordinary
end BLBMS
