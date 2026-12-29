import Std

/-!
BLBMS v2. A column and a head each have one vertex.  A vertex at
depth d has exactly the following vertices of depth > d, up to the first
return to depth ≤ d, as its descendants.  Thus a right cut is just take.
Even depths are columns, odd depths are heads. Addresses start with zero.
An end reference is the number of the corresponding column vertex.
-/
namespace BLBMS
set_option autoImplicit false

structure Cell where
  depth : Nat
  addr : Nat := 0
  star : Bool := false
  goal : Nat := 0
  deriving Repr, DecidableEq, BEq, Inhabited

abbrev Graph := List Cell

def Cell.column (z : Cell) : Bool := z.depth % 2 == 0

def col (d : Nat) : Cell := { depth := d }
def head (d r : Nat) (s : Bool := false) (g : Nat := 0) : Cell :=
  ⟨d, r, s, g⟩

/-- The auxiliary column at the top is present also for n = 0. -/
def seed (n : Nat) : Graph :=
  col 0 :: (List.range n).flatMap fun j =>
    [col (2*j), head (2*j+1) j false (2*j)]

def cell (a : Graph) (i : Nat) : Cell := a[i]?.getD default

def part (a : Graph) (i j : Nat) : Graph := (a.drop i).take (j-i)

def interval (i j : Nat) : List Nat := List.range' i (j-i)

def comesBack (a : Graph) (i : Nat) : Bool :=
  (a.drop (i+1)).any fun x => x.depth ≤ (cell a i).depth

/-- Right-spine normalization without changing the fixed references. -/
def norm (a : Graph) : Graph :=
  a.mapIdx fun i x => {x with star := x.star && comesBack a i}

/-- At a boundary between actual FS calls the notation stores the
matrix only; the scan table is private to one call. -/
def forget (a : Graph) : Graph := a.map fun z => {z with goal := 0}

def canon (a : Graph) : Graph := forget (norm a)

def start (n : Nat) : Graph := forget (seed n)

def key (a : Graph) : List (Nat × Nat) := a.map fun x => (x.depth,x.addr)

def precedes (x y : Nat × Nat) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

def Less (a b : Graph) : Prop := List.Lex precedes (key a) (key b)

/-- The first vertex after i and all its descendants, or the length. -/
def past (a : Graph) (i : Nat) : Nat :=
  ((interval (i+1) a.length).find? fun j =>
    (cell a j).depth ≤ (cell a i).depth).getD a.length

/-- Immediate enclosing vertex, for positive depth only. -/
def owner (a : Graph) (i : Nat) : Nat :=
  ((List.range i).reverse.find? fun j => (cell a j).depth < (cell a i).depth).getD 0

/-- Visible columns strictly before the current column t.
A sibling at the same depth leaves the older column visible. -/
def visible (a : Graph) (t : Nat) : List Nat :=
  (List.range t).filter fun i =>
    (cell a i).column && (interval (i+1) (t+1)).all fun j =>
      (cell a i).depth ≤ (cell a j).depth

def heads (a : Graph) (r : Nat) : List Nat :=
  (interval (r+1) (past a r)).filter fun i => (cell a i).depth == (cell a r).depth + 1

def parent (a : Graph) (i : Nat) : Nat :=
  (visible a (owner a i))[(cell a i).addr]?.getD 0

/-- The endpoint itself does not have to carry a star. -/
def allStar (a : Graph) (r : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, i =>
    let x := cell a i
    !x.column && (owner a i == r || (x.star && allStar a r fuel x.goal))

def partners (a : Graph) (r t i : Nat) : List Nat :=
  (heads a t).filter fun j => j < i && allStar a r a.length j

def scan (a : Graph) (i : Nat) : Nat :=
  let t := owner a i
  let r := parent a i
  (heads a r)[(partners a r t i).length]?.getD r

def forScan (b : Graph) (z : Cell) := b ++ [{z with goal := 0}]

def readCell (b : Graph) (z : Cell) : Cell :=
  if z.column then {z with goal := 0}
  else {z with goal := scan (forScan b z) b.length}

def push (b : Graph) (z : Cell) : Graph := b ++ [readCell b z]

/-- The non-goal fields determine all scan results in order. -/
def inspect (a : Graph) : Graph := a.foldl push []

/-- The lexical fields compare the current depth before the head address.
A return to a shallower list terminates the deeper list first. -/
theorem precedes_trans {x y z : Nat × Nat} (u : precedes x y) (v : precedes y z) :
    precedes x z := by
  unfold precedes at *
  omega

theorem precedes_irrefl (x : Nat × Nat) : ¬precedes x x := by
  unfold precedes
  omega

theorem precedes_tri (x y : Nat × Nat) : precedes x y ∨ x = y ∨ precedes y x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [precedes]
  omega

@[simp] theorem seed_zero : seed 0 = [col 0] := rfl

theorem seed_add (n m : Nat) :
    seed (n+m) = seed n ++ (List.range' n m).flatMap fun j =>
      [col (2*j), head (2*j+1) j false (2*j)] := by
  simp only [seed, List.range_add, List.flatMap_append, List.cons_append, List.range'_eq_map_range]

theorem seed_succ (n : Nat) :
    seed (n+1) = seed n ++ [col (2*n), head (2*n+1) n false (2*n)] := by
  rw [seed_add]
  simp

theorem seed_prefix {n m : Nat} (h : n ≤ m) : seed n <+: seed m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [seed_add]
  exact ⟨_,rfl⟩

@[simp] theorem seed_length (n : Nat) : (seed n).length = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n h => rw [seed_succ, List.length_append, h]; simp; omega

@[simp] theorem length_norm (a : Graph) : (norm a).length = a.length := by
  simp [norm]

@[simp] theorem key_norm (a : Graph) : key (norm a) = key a := by
  apply List.ext_getElem <;> simp [norm, key]

end BLBMS
