import Seeds

/-! Read the ordinary copy formula as a sequence of insertions before a
    virtual final column. All predicates in this file are about the output
    cells and addresses. There are no semantic hypotheses about labels. -/
namespace WBM
open Columns

def insertAt (p x r : Nat) (E : Edges) : Edges := fun i k v =>
  if i < x then E i k v else if i=x then
    if k<r then E x k v else E p k v
  else ∃ u, E (p+(i-x)) k u ∧ v=shift p x u

theorem insert_ok {p x r E} (h : p<x) (e : E x r p) :
    Insert p x r E (insertAt p x r E) := by
  refine ⟨h,e,?_,?_,?_⟩
  · intro i k u ix
    simp only [insertAt, if_pos ix]
    exact id
  · intro k u edge
    simp only [insertAt, Nat.lt_irrefl, if_false, if_true] at edge
    by_cases kr : k<r
    · exact .inl ⟨kr,by simpa [kr] using edge⟩
    · exact .inr (by simpa [kr] using edge)
  · intro i k v pi _ edge
    have hi : shift p x i = x+(i-p) := if_neg (by omega)
    have gt : x < shift p x i := by omega
    have eq : p + (shift p x i - x) = i := by omega
    simpa only [insertAt,if_neg (Nat.not_lt.mpr (Nat.le_of_lt gt)),if_neg
      (Nat.ne_of_gt gt),eq] using edge

theorem insert_pivot {p x r E} (h : p<x) (e : E x r p) :
    insertAt p x r E (shift p x x) r x := by
  have endpt : shift p x x=x+(x-p) := if_neg (by omega)
  have gt : x < shift p x x := by omega
  have eq : p+(shift p x x-x)=x := by omega
  unfold insertAt
  rw [if_neg (by omega),if_neg (by omega),eq]
  exact ⟨p,e,by simp [shift]⟩

/-- After one insertion, the old tip is the new pivot. -/
def blocks (r : Nat) : Nat → Nat → Nat → Edges → Board
  | 0, _, x, E => ⟨x,E⟩
  | n+1, p, x, E => blocks r n x (shift p x x) (insertAt p x r E)

theorem blocks_copies {x E p r} (h : p<x) (e : E x r p) (n : Nat) :
    Copies x E (blocks r n p x E).width (blocks r n p x E).edges := by
  suffices ∀ k y F z, Copies x E y F → z<y → F y r z →
      Copies x E (blocks r k z y F).width (blocks r k z y F).edges from
      this n x E p .none h e
  intro k
  induction k with
  | zero => exact fun _ _ _ s _ _ => s
  | succ k ih =>
    intro y F z s zy pivot
    rw [blocks]
    apply ih _ _ _ (.snoc s (insert_ok zy pivot)) _ (insert_pivot zy pivot)
    unfold shift; split <;> omega

/-- Matrix conditions checked after erasing lower colours and trimming
    trailing blanks. In the active case the proof needs no matrix rule. -/
def MatrixCopy (n : Nat) (U V : Board) : Prop :=
  ∃ x p r, V.width=x+1 ∧ p<x ∧ V.edges x r p ∧
    U.width≤(blocks r n p x V.edges).width ∧
    ∀ i k v, i<U.width → U.edges i k v → (blocks r n p x V.edges).edges i k v

theorem MatrixCopy.passive {n U V} (h : MatrixCopy n U V) : Passive U V := by
  obtain ⟨x,p,r,eq,lt,e,w,s⟩ := h
  exact ⟨_,_,_,eq,blocks_copies lt e n,w,s⟩

theorem blank_drop {d} {t : Tape} {x : Cell} (dx : x.d=d) :
    Passive (matrix d t) (matrix d (x::t)) := by
  have hint : ∀ t : Tape, (matrix d t).width ≤ t.length+1 ∧
      ∀ i r u, i<(matrix d t).width → (matrix d t).edges i r u → wires d t i r u := by
    intro t
    induction t with
    | nil =>
      simp [matrix,wires]
    | cons c t ih =>
      rw [matrix]
      split
      · exact ⟨by simp,fun _ _ _ _ e => e⟩
      · refine ⟨by simp;omega,?_⟩
        intro i r u hi e
        simp only [wires,if_neg (show i ≠ t.length+1 by omega)]
        exact ih.2 _ _ _ hi e
  have b := hint t
  have sz : (matrix d (x::t)).width=t.length+2 := by simp [matrix,dx]
  refine ⟨t.length+1,_,_,sz,.none,b.1,?_⟩
  intro i r v hi e
  rw [matrix,if_pos dx]
  change wires d (x::t) i r v
  simp only [wires,if_neg (show i ≠ t.length+1 by omega)]
  exact b.2 _ _ _ hi e

end WBM
