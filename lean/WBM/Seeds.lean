import Layers
namespace WBM
open WBM.Control

/-- One marked column. Only the diagonal of the active spine is
    needed in WBM, so a partial diagonal is allowed. -/
theorem birth {w : Word} {c : Column} (eq : c.b=c.a)
    (diag : Diagonal (atCol w c.b) c.m) (prev : Born (atCol w c.b)) :
    Born (c::w) := by
  have put := add_column w c
  rw [←eq,decide_eq_true (show c.b=c.b from rfl)] at put
  exact Born.next prev put diag

def edgeId (d n : Nat) : Wire :=
  fun k i j => i=j ∧ i≤n ∧ 1≤i ∧ 1≤k ∧ k≤d
def triangle (d : Nat) : Nat → Tape
  | 0 => []
  | n+1 => ⟨⟨(d,n+1),n,n,edgeId d n⟩,List.replicate (n+1) n⟩ :: triangle d n

@[simp] theorem length_triangle (d n : Nat) : (triangle d n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [triangle,ih]

@[simp] theorem hist_length (t : Tape) : (history t).length=t.length := by
  simp [history]

theorem tri_born (d n : Nat) : Born (history (triangle d n)) := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    have sz : (history (triangle d n)).length=n := by simp
    have same : atCol (history (triangle d n)) n = history (triangle d n) := by
      simp [atCol,sz]
    change Born (⟨(d,n+1),n,n,edgeId d n⟩ :: history (triangle d n))
    apply birth rfl
    · change Diagonal (atCol (history (triangle d n)) n) (edgeId d n)
      rw [same]
      intro k i j h
      exact ⟨h.1,by rw [sz]; exact h.2.1⟩
    · exact same.symm ▸ ih

theorem tri_cap (d n : Nat) : Cap d (triangle d n) := by
  induction n with
  | zero => intro c e; cases e
  | succ n ih =>
    intro c e
    rw [triangle] at e
    rcases List.mem_cons.mp e with rfl|m
    · exact Nat.le_refl _
    · exact ih _ m

theorem tri_left (d n : Nat) : Left (triangle d n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [triangle,Left]
    refine ⟨ih,?_⟩
    intro i e
    change i ∈ List.replicate (n+1) n at e
    have eq : i=n := (List.mem_replicate.mp e).2
    simp [eq]

theorem tri_roots (d n r : Nat) : ∀ w ∈ live r (triangle d n), Born w := by
  induction n with
  | zero => intro c e; cases e
  | succ n ih =>
    rw [triangle,live]
    split
    · intro w e
      rcases List.mem_cons.mp e with rfl | m
      · exact tri_born d (n+1)
      · exact ih _ m
    · exact ih

/-- The entire WBM overrelation starting with a triangle, including
    arbitrary finite colours, arbitrary initial heights and the flat case.
    The ordinary seed S_(d+1) for positive d has just one such column. -/
theorem triangle_accessible (d n : Nat) : Acc Step (triangle d n) :=
  accessible (tri_cap d n) (tri_left d n) (tri_roots d n)

theorem no_chain (d n : Nat) (f : Nat → Tape)
    (start : f 0 = triangle d n) (next : ∀ i, Step (f (i+1)) (f i)) : False := by
  have v := triangle_accessible d n
  suffices ∀ t : Tape, Acc Step t → ∀ i, f i=t → False from this _ v 0 start
  intro t a
  induction a with
  | intro t _ ih =>
    intro i e
    exact ih (f (i+1)) (e ▸ next i) _ rfl
end WBM
