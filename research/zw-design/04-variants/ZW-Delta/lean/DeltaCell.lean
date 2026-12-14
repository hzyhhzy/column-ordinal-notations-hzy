import Semantics
import DeltaMode

/- The parallel list of actual sources and the base below are values,
   obtained by dereferencing the backward indices in the Python rule.
   The control ZWr.Col is already projected: high cells have height z.h+1,
   low cells have height 2 and a control of height 2. -/
namespace ZWDelta

inductive Col where
  | one
  | cell (low : Bool) (z : ZWr.Col) (p : Col) (sources : List Col)

def Col.refs : Col → List Col
  | .one => []
  | .cell _ _ _ w => w

/-- The digit, including the contribution of the base. -/
def Col.h : Col → Nat
  | .one => 1
  | .cell low z p _ => p.h + (if low then 1 else max 1 z.h)

@[simp] theorem h_one : Col.one.h = 1 := rfl
@[simp] theorem h_cell (l z p w) :
    (Col.cell l z p w).h = p.h + (if l then 1 else max 1 z.h) := rfl
@[simp] theorem refs_cell (l z p w) : (Col.cell l z p w).refs = w := rfl

theorem pos (x : Col) : 0 < x.h := by
  cases x with
  | one => exact Nat.zero_lt_one
  | cell l z p w => simp only [h_cell]; split <;> omega

abbrev Feed := Nat → Col
abbrev Word := List Col
def top : Feed
  | 0 => .one
  | 1 => .cell true (ZWr.seed 2) .one []
  | i+2 => .cell false (ZWr.seed (i+2)) .one []

/-- One fixed template, using the preceding copy as its new base. -/
def chain (l : Bool) (z : ZWr.Col) (p : Col) (w : Word) : Nat → Col
  | 0 => .cell l z p w
  | j+1 => .cell l z (chain l z p w j) w

def series (z : ZWr.Col) (p : Col) (w : Word) : Nat → Col
  | 0 => .cell false (ZWr.branch z 0) p w
  | j+1 =>
    let t := series z p w j
    .cell false (ZWr.branch z (j+1)) p (t.refs ++ [t])

def active (e : ZWr.Wire) : Bool :=
  match e.cut with
  | none => false
  | some i => e.f i == i

def discard (z : ZWr.Col) : Bool :=
  dropInactive && !(List.range z.tab.length).any (fun i => active (z.tab.row i))

def nextLow (z : ZWr.Col) (q : Col) (w : Word) : Col :=
  if discard z then .cell true (ZWr.seed 2) q [] else .cell true z q w

def fromThree (z : ZWr.Col) (p : Col) (w : Word) : Nat → Col
  | 0 => .cell true z p w
  | j+1 => nextLow z (fromThree z p w j) w

@[simp] theorem h_nextLow (z q w) : (nextLow z q w).h = q.h+1 := by
  unfold nextLow; split <;> rfl

def deliver (z : ZWr.Col) (p : Col) (w : Word) (r j : Nat) : Col :=
  let e := z.tab.row r
  let t := w[r]?.getD .one
  if z.h=2 ∧ active e = true then
    chain false (ZWr.back z.tab e) p (t.refs ++ w) j
  else t

def supply : Col → Feed
  | .one => fun _ => .one
  | .cell true z p w => fun k =>
    match k % (z.tab.length+1) with
    | 0 => p
    | r+1 => deliver z p w r (k / (z.tab.length+1))
  | .cell false z p w => fun k =>
    if 2 < z.h then series z p w k
    else if z.h=2 then fromThree z p w k else p

def width : Col → Nat
  | .one => 0
  | .cell true z _ _ => z.tab.length+1
  | .cell false _ _ _ => 1

theorem supply_lt {X : Col} (h : 1<X.h) : (supply X 0).h+1=X.h := by
  cases X with
  | one => simp at h
  | cell l z p w =>
    cases l
    · simp only [supply]
      split
      · rw [series, h_cell, h_cell, ZWr.branch_h]
        simp only [Bool.false_eq_true,if_false]
        omega
      · split <;> simp [fromThree] <;> omega
    · simp [supply]

/-- Include stored sources among dependencies, even when they are live. -/
def Child (y x : Col) : Prop := y ∈ x.refs ∨ 1 < x.h ∧ ∃ j, y = supply x j
abbrev Good (x : Col) := Acc Child x
def AllGood (w : Word) := ∀ t, t ∈ w → Good t

theorem child_supply {X : Col} (h : 1<X.h) (j : Nat) : Child (supply X j) X :=
  Or.inr ⟨h,j,rfl⟩

theorem good_one : Good .one := by
  constructor
  intro y hy
  simp [Child,Col.refs] at hy

theorem stored {x} (ok : Good x) : AllGood x.refs :=
  fun _ h => ok.inv (Or.inl h)

theorem good_cell {l z p w} (ok : AllGood w)
    (children : ∀ j, Good (supply (.cell l z p w) j)) : Good (.cell l z p w) := by
  constructor
  intro y hy
  rcases hy with old | ⟨_,j,rfl⟩
  · exact ok y old
  · exact children j

theorem empty_low {q : Col} (ok : Good q) :
    Good (.cell true (ZWr.seed 2) q []) := by
  apply good_cell (by intro t h; contradiction)
  intro j
  have e : (ZWr.seed 2).tab.length = 0 := rfl
  simp [supply,e,Nat.mod_one]
  exact ok

theorem append_good {v w : Word} (a : AllGood v) (b : AllGood w) :
    AllGood (v++w) := by
  intro y hy
  exact (List.mem_append.mp hy).elim (a y) (b y)

theorem chain_good {l z p w} (make : ∀ q, Good q → Good (.cell l z q w))
    (ok : Good p) (j) : Good (chain l z p w j) := by
  induction j with
  | zero => exact make _ ok
  | succ _ ih => exact make _ ih

theorem good_row {w : Word} (ok : AllGood w) (r : Nat) :
    Good (w[r]?.getD .one) := by
  by_cases lt : r < w.length
  · simpa [lt] using ok _ (List.getElem_mem lt)
  · simp [Nat.le_of_not_gt lt,good_one]

theorem lift (z : ZWr.Col) (acc : Acc ZWr.Child z) :
    ∀ (l : Bool) (p : Col) (w : Word), Good p → AllGood w → Good (.cell l z p w) := by
  induction acc with
  | intro z _ ih =>
    have lower : ∀ (p : Col) (w : Word), Good p → AllGood w → Good (.cell true z p w) := by
      intro p w base ok
      apply good_cell ok
      intro j
      have bound : j%(z.tab.length+1)<z.tab.length+1 := Nat.mod_lt _ (by omega)
      simp only [supply]
      split
      · exact base
      · rename_i r eq
        have source := good_row ok r
        unfold deliver
        dsimp only
        split
        · rename_i h
          have e : ZWr.Child (ZWr.back z.tab (z.tab.row r)) z := .ret h.1 (by omega)
          exact chain_good (fun q g => ih _ e false q _ g
             (append_good (stored source) ok)) base _
        · exact source
    intro l p w base ok
    cases l
    · apply good_cell ok
      intro j
      simp only [supply]
      split
      · rename_i high
        induction j with
        | zero => exact ih _ (.grow high 0) false p w base ok
        | succ j h =>
          have sing : AllGood [series z p w j] := by
            intro y hy
            rw [List.mem_singleton.mp hy]
            exact h
          exact ih _ (.grow high (j+1)) false p _ base (append_good (stored h) sing)
      · split
        · induction j with
          | zero => exact lower p w base ok
          | succ j ih =>
            rw [fromThree,nextLow]
            split
            · exact empty_low ih
            · exact lower _ w ih ok
        · exact base
    · exact lower p w base ok

theorem good_top (j : Nat) : Good (top j) := by
  have empty : AllGood [] := by intro c e; contradiction
  match j with
  | 0 => exact good_one
  | 1 => exact lift _ (ZWr.child_accessible 2) true _ _ good_one empty
  | i+2 => exact lift _ (ZWr.child_accessible (i+2)) false _ _ good_one empty
end ZWDelta
