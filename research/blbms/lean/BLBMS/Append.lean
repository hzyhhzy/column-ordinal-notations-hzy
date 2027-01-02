import BLBMS.Paste

namespace BLBMS
set_option autoImplicit false

variable {a b c : Graph} {i j k l n r t d x y z : Nat}

theorem part_len (a : Graph) (p : j ≤ a.length) (i : Nat) :
    (part a i j).length = j-i := by
  simp [part]; omega

theorem part_cell (a : Graph) (p : j ≤ a.length) (u : i ≤ k) (v : k < j) :
    cell (part a i j) (k-i) = cell a k := by
  rw [cell_eq_get (by rw [part_len a p]; omega : k-i < (part a i j).length),
    cell_eq_get (by omega : k < a.length)]
  simp [part,Nat.add_sub_of_le u]

theorem read_append (a : Graph) (p : i < b.length) :
    cell (a ++ b) (a.length+i) = cell b i := by
  simp [cell,p]

theorem mapped_cell (h : i < a.length) (f : Cell → Cell) :
    cell (a.map f) i = f (cell a i) := by
  simp [cell,h]

theorem copy_cell {g : Cell → Cell} (r : b.length = l+d)
    (h : j ≤ a.length) (u : l ≤ x) (v : x < j) :
    cell (b ++ (part a l j).map g) (x+d) = g (cell a x) := by
  have k : x-l < (part a l j).length := by rw [part_len _ h]; omega
  rw [show x+d = b.length+(x-l) by omega,read_append _ (by simpa using k),
    mapped_cell k,part_cell _ h u v]

theorem Opening.extend {n : Nat} (p : Same a b n) (u : a.length = n)
    (q : IsCol a r) (f : past a r = n)
    (h : n < b.length → (cell b n).depth ≤ (cell b r).depth+1)
    (k : ∀ ⦃i⦄, n ≤ i → i < b.length → (cell b r).depth ≤ (cell b i).depth) :
    Opening b r n := by
  have L := q.bound
  rw [u] at L
  refine ⟨p.key.col L q,L,p.right,Nat.le_of_not_gt ?_,h,k⟩
  intro w
  have v := p.symm.key.past_eq w
  omega

theorem Opening.whole (p : IsCol a t) (q : i ∈ heads a t) (h : past a i = a.length) :
    Opening a t i := by
  have e := head_within q
  have g := (head_mem q).2.2
  refine ⟨p,e.1,Nat.le_of_lt e.bound,Nat.le_of_lt e.2,fun _ => Nat.le_of_eq g,?_⟩
  intro j l b
  rcases Nat.eq_or_lt_of_le l with rfl|w
  · omega
  have := past_gap w (by omega : j < past a i)
  omega

theorem Opening.truncate (p : Opening a r l) (h : l ≤ n) :
    Opening (a.take n) r l := by
  have s := take_window a n
  have L : l ≤ (a.take n).length := by rw [List.length_take]; have := p.stop; omega
  have k := p.beginLt
  have q := Nat.lt_of_lt_of_le k L
  refine ⟨s.col q p.col,k,L,?_,?_,?_⟩
  · apply Nat.le_of_not_gt
    intro u
    have f := s.symm.past_eq (Nat.lt_of_lt_of_le u L)
    have := p.inside
    omega
  · intro m
    rw [← s.depth m,← s.depth q]
    exact p.first (Nat.lt_of_lt_of_le m s.left)
  intro x i j
  rw [← s.depth j,← s.depth q]
  exact p.floor i (Nat.lt_of_lt_of_le j s.left)

theorem past_take (a : Graph) (n i : Nat) (p : n ≤ past a i) :
    past (a.take n) i = (a.take n).length := by
  apply Nat.le_antisymm (past_le _ _)
  apply Nat.le_of_not_gt
  intro l
  have := (take_window a n).symm.past_eq l
  have : (a.take n).length ≤ n := by rw [List.length_take]; omega
  omega

theorem head_terminal (h : x ∈ heads a t) (v : past a x = a.length)
    (m : y ∈ heads a t) : y ≤ x := by
  apply Nat.le_of_not_lt
  intro w
  have := head_disjoint h m w
  have := (head_within m).bound
  omega

theorem last_right (h : x ∈ heads a r)
    (u : past a x = a.length) : past a r = a.length :=
  Nat.le_antisymm (past_le _ _) (u ▸ (head_within h).nested)

theorem same_seam (s : Form a) (q : Same a b n) (l : i < n) (k : IsHead a i)
    (m : ¬marked a i) (p : parent b j = parent a i) (h : dest b j = dest a i) :
    Seam b i j := by
  have w := q.ray s (Ray.direct s k) l
  have e : (cell a i).star = false := Bool.eq_false_iff.mpr m
  rw [e] at w
  unfold Seam
  rw [p,h]
  exact ⟨_,_,w,rfl⟩

end BLBMS
