import Prefix

/-! The opening of each seed in the exact parent/colour coordinates. -/
namespace WBM
open WBM.Control Columns

def baseCell (d n : Nat) : Cell :=
  ⟨⟨(d,n+1),n,n,edgeId d n⟩,List.replicate (n+1) n⟩

theorem base_reset (d n : Nat) : Reset (triangle d n) (baseCell d n) := by
  have same : atCol (history (triangle d n)) n = history (triangle d n) := by
    simp [atCol]
  refine ⟨rfl,?_,?_⟩
  · change Diagonal (atCol (history (triangle d n)) n) (edgeId d n)
    rw [same]
    intro k i j h
    exact ⟨h.1,by simpa using h.2.1⟩
  · change Born (atCol (history (triangle d n)) n)
    rw [same]
    exact tri_born d n

theorem base_idle (d n : Nat) : Idle (baseCell (d+1) 0) [] (triangle d n) := by
  induction n with
  | zero => exact .erase
  | succ n ih => exact .lower ih (Nat.lt_succ_self d) (fun _ => base_reset d n)

theorem base_copy {v d} (n : Nat) (sz : (matrix d v).width=0) :
    MatrixCopy n (matrix d v) (matrix d (triangle d 1)) := by
  refine ⟨1,0,0,?_,by decide,?_,?_,?_⟩
  · simp [triangle,matrix,Cell.d]
  · simp [triangle,matrix,Cell.d,wires]
  · rw [sz]; exact Nat.zero_le _
  · intro i k u no
    omega

theorem opening (d n : Nat) : Move (triangle d n) (triangle (d+1) 1) := by
  have sz : (matrix (d+1) (triangle d n)).width=0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [triangle,matrix,Cell.d] using ih
  exact .quiet (Nat.zero_lt_succ d) (by decide : 1<2) (base_idle d n)
    (tri_left d n) (base_copy n sz)

def blank : Cell := ⟨⟨(0,0),0,0,fun _ _ _ => False⟩,[]⟩
def flats (n : Nat) : Tape := List.replicate n blank

theorem omega_opening (n : Nat) : Move (flats n) (triangle 1 1) := by
  have h : Idle (baseCell 1 0) [] (flats n) ∧ Left (flats n) ∧ (matrix 1 (flats n)).width=0 := by
    induction n with
    | zero => exact ⟨.erase,trivial,rfl⟩
    | succ n ih =>
      have ft : flats (n+1)=blank::flats n := List.replicate_succ
      rw [ft]
      refine ⟨.lower ih.1 (by decide : 0<1) (fun h => False.elim (by
        change 2≤0 at h; omega)),⟨ih.2.1,fun _ e => ?_⟩,?_⟩
      · cases e
      · simpa [matrix,blank,Cell.d] using ih.2.2
  exact .quiet (by decide : 0<1) (by decide : 1<2) h.1 h.2.1 (base_copy n h.2.2)

/-- Every policy that uses the stated first move at all positive seeds
    contains the necessary seed-to-seed paths. -/
theorem seed_nested {R : Tape → Tape → Prop}
    (start : ∀ d n, R (triangle (d+1) n) (triangle (d+2) 1)) : Nested R :=
  fun d => Path.step (start d 1) Path.refl

end WBM
