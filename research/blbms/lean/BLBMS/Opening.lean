import BLBMS.Seed

/-! A cut in a column before a whole head, or at the end of the
column. The appended part never descends below the column's level. -/
namespace BLBMS
set_option autoImplicit false

structure Same (a b : Graph) (n : Nat) : Prop where
  left : n ≤ a.length
  right : n ≤ b.length
  eq : ∀ ⦃i⦄, i < n → cell a i = cell b i

structure Opening (a : Graph) (r l : Nat) : Prop where
  col : IsCol a r
  beginLt : r < l
  stop : l ≤ a.length
  inside : l ≤ past a r
  first : l < a.length → (cell a l).depth ≤ (cell a r).depth + 1
  floor : ∀ ⦃x⦄, l ≤ x → x < a.length → (cell a r).depth ≤ (cell a x).depth

variable {a b c : Graph} {i j k l x y z r t n : Nat}

theorem Same.symm (e : Same a b n) : Same b a n :=
  ⟨e.right,e.left,fun _ h => (e.eq h).symm⟩

theorem Same.key (e : Same a b n) : Window a b n :=
  .of_eq e.left e.right fun _ h => e.eq h

theorem Same.down (e : Same a b n) (q : k ≤ n) : Same a b k :=
  ⟨Nat.le_trans q e.left,Nat.le_trans q e.right,fun _ l => e.eq (Nat.lt_of_lt_of_le l q)⟩

theorem Same.trans (e : Same a b n) (f : Same b c n) : Same a c n :=
  ⟨e.left,f.right,fun _ h => (e.eq h).trans (f.eq h)⟩

theorem Same.take (e : Same a b n) : a.take n = b.take n := by
  have := e.left
  have := e.right
  apply List.ext_getElem (by simp; omega)
  intro i g _
  have h : i < n := by simp at g; omega
  rw [← cell_eq_get g,← cell_eq_get (by simp; omega : i < (b.take n).length),
      take_cell _ h,take_cell _ h,e.eq h]

theorem Same.of_take (h : a.take n = b.take n) (p : n ≤ a.length) : Same a b n := by
  have v := congrArg List.length h
  simp at v
  refine ⟨p,by omega,fun i e => ?_⟩
  rw [← take_cell a e,h,take_cell b e]

theorem Same.clip (s : Same a b b.length) : Clip a b := by
  refine ⟨s.key,?_,?_,?_⟩
  · intro i h; rw [dest,dest,s.eq h]
  · intro i h; unfold marked; rw [s.eq h]; exact id
  intro i h _; unfold marked; rw [s.eq h]; exact id

theorem Same.cut (a : Graph) (n : Nat) : Same a (a.take n) (a.take n).length := by
  refine ⟨by simp; omega,Nat.le_refl _,fun i h => ?_⟩
  rw [List.length_take] at h
  exact (take_cell a (by omega)).symm

theorem Same.leftArg (a b : Graph) : Same a (a++b) a.length := by
  refine ⟨Nat.le_refl _,by simp,fun i h => ?_⟩
  unfold cell
  rw [List.getElem?_append_left h]

theorem Same.dest (s : Same a b n) (h : i < n) : BLBMS.dest a i = BLBMS.dest b i :=
  congrArg Cell.goal (s.eq h)

theorem Same.mark (s : Same a b n) (h : i < n) : marked a i ↔ marked b i := by
  rw [marked,marked,s.eq h]

theorem Same.ray (e : Same a b n) (s : Form a) {d : Bool}
    (q : Ray a x r y d) (h : x < n) : Ray b x r y d := by
  induction q with
  | stop v => exact .stop (e.key.slot h v)
  | hop u _ ih =>
    have l := ih (Nat.lt_trans (s.dest_lt u) h)
    rw [e.dest h] at l
    rw [e.eq h]
    exact .hop (e.key.head h u) l

theorem Same.seam (e : Same a b n) (s : Form a) (h : x < n) (v : y < n)
    (q : Seam a x y) : Seam b x y := by
  obtain ⟨z,d,p,w⟩ := q
  unfold Seam
  rw [← e.key.root v,← e.dest v]
  exact ⟨_,_,e.ray s p h,w⟩

theorem Same.link (e : Same a b n) (s : Form a) (h : x < n) (u : IsHead a x) :
    Link b x := by
  have q := s.link u
  have k := Nat.lt_trans (u.attached s.scope).1 h
  constructor
  · rw [← e.dest h,← e.key.root h]
    exact e.key.slot (Nat.lt_trans q.pastTarget k) q.target
  · rw [← e.dest h,← e.key.own h]
    exact q.pastTarget
  · rw [← e.dest h,← e.key.root h,← e.key.own h]
    intro w
    rw [← e.key.past_eq (Nat.lt_of_le_of_lt (q.closed w) k)]
    exact q.closed w
  rw [← e.mark h,← e.dest h,← e.key.root h,← e.key.own h]
  intro w
  rw [← e.key.past_eq (Nat.lt_of_le_of_lt (q.donor w).2 k)]
  exact q.donor w

theorem owner_is (q : i < j) (p : (cell a i).depth < (cell a j).depth)
    (h : ∀ k, i < k → k < j → (cell a j).depth ≤ (cell a k).depth) : owner a j = i := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro k
    have l := owner_lt (a := a) (by omega : j > 0)
    have v := h _ k l
    unfold owner at v k
    cases e : (List.range j).reverse.find? (fun u => (cell a u).depth < (cell a j).depth) with
    | none => rw [e] at k; simp at k
    | some u =>
      rw [e] at v
      have d := List.find?_some e
      exact Nat.not_lt_of_ge v (of_decide_eq_true d)
  exact Nat.le_of_not_gt (fun l => Nat.not_le_of_lt p (owner_gap l q))

theorem owner_step (w : Within a i j) (h : (cell a i).depth + 1 = (cell a j).depth) :
    owner a j = i := by
  apply owner_is w.1 w.depth
  intro k p l
  have := (w.right p (Nat.le_of_lt l)).depth
  omega

theorem Opening.visible (q : Opening a r l) (e : l ≤ x) (h : x < a.length) :
    r ∈ BLBMS.visible a x := by
  refine visible_mem.mpr ⟨Nat.lt_of_lt_of_le q.beginLt e,q.col.kind,?_⟩
  intro j m u
  rcases Nat.lt_or_ge j l with p|p
  · exact Nat.le_of_lt (past_gap m (Nat.lt_of_lt_of_le p q.inside))
  exact q.floor p (Nat.lt_of_le_of_lt u h)

theorem Opening.ends (q : Opening a r l) (m : y ∈ heads a r) (p : y < l) :
    past a y ≤ l := by
  rcases Nat.eq_or_lt_of_le q.stop with u|u
  · exact Nat.le_trans (past_le _ _) (Nat.le_of_eq u.symm)
  exact past_min p u (Nat.le_trans (q.first u) (Nat.le_of_eq (head_mem m).2.2.symm))

theorem Opening.no_side (q : Opening a r l) (_h : IsCol a x) (p : r < x) (u : x < l) :
    past a x ≤ l := by
  rcases Nat.eq_or_lt_of_le q.stop with e|e
  · exact Nat.le_trans (past_le _ _) (Nat.le_of_eq e.symm)
  have v := past_gap p (Nat.lt_of_lt_of_le u q.inside)
  exact past_min u e (Nat.le_trans (q.first e) v)

theorem Opening.old_col (q : Opening a r l) (m : l ≤ x) (h : x < a.length)
    (p : y ∈ BLBMS.visible a x) (u : y < l) : y ≤ r := by
  apply Nat.le_of_not_lt
  intro v
  have w := (visible_mem.mp p).2.2 l u m
  have L := q.first (Nat.lt_of_le_of_lt m h)
  have d := past_gap v (Nat.lt_of_lt_of_le u q.inside)
  have F := (visible_mem.mp p).2.1
  have N := q.col.kind
  simp [Cell.column] at F N
  omega

theorem Opening.external (q : Opening a r l) (p : x < r) (h : y = r ∨ l ≤ y)
    (u : y < a.length) (m : past a x ≤ y) : past a x ≤ r := by
  rcases h with rfl|e
  · exact m
  apply Nat.le_of_not_lt
  intro k
  have g := (visible_mem.mp (q.visible e u)).2.2
  have A := g _ k m
  have B := past_depth (Nat.lt_of_le_of_lt m u)
  have C := past_gap p k
  omega

theorem Opening.owner (q : Opening a r l) (s : inScope a) (e : l ≤ x)
    (p : IsHead a x) : BLBMS.owner a x = r ∨ l ≤ BLBMS.owner a x := by
  have v := p.attached s
  have d := (head_scope s p.bound p.kind).1
  have F := q.floor e p.bound
  have g := q.col.kind
  have w := p.kind
  simp [Cell.column] at g w
  rcases Nat.lt_or_ge (BLBMS.owner a x) l with k|k
  · left
    have z := p.ownerCol s
    rcases Nat.lt_trichotomy (BLBMS.owner a x) r with u|u|u
    · have j := (v.right u (by have := q.beginLt; omega)).depth; omega
    · exact u
    have t := q.no_side z u k
    have := v.2
    omega
  exact .inr k

end BLBMS
