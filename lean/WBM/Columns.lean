import Std

/-!
A nondeterministic superset of the control moves of WBM.
Words are stored newest first.
The fixed column 0 is implicit. A wire has arguments (level,source,target).
We allow arbitrary relations in place of finite tables, arbitrary decreases
of height, and arbitrary choices amongst the eligible columns. In particular
there is no well-foundedness check in the rules.
-/
namespace WBM.Control

abbrev Height := Nat × Nat

def Below (x y : Height) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

theorem below_wf : WellFounded Below := by
  constructor
  intro u
  obtain ⟨d,r⟩ := u
  induction d using Nat.strongRecOn generalizing r with
  | ind d ih =>
    induction r using Nat.strongRecOn with
    | ind r jh =>
      constructor
      rintro ⟨x,y⟩ (h | ⟨h,e⟩)
      · exact ih x h y
      · change x = d at h
        subst x
        exact jh y e

abbrev Wire := Nat → Nat → Nat → Prop

structure Column where
  h : Height
  b : Nat
  a : Nat
  m : Wire

abbrev Word := List Column

def altitude : Word → Height
  | [] => (0,0)
  | c::_ => c.h

def atCol (w : Word) (i : Nat) : Word := w.drop (w.length - i)

@[simp] theorem col_self (w : Word) : atCol w w.length = w := by simp [atCol]
@[simp] theorem col_zero (w : Word) : atCol w 0 = [] := by simp [atCol]
theorem col_len (w : Word) (i : Nat) : (atCol w i).length ≤ w.length := by
  simp [atCol]

/-- A marked slot in the active b-chain, available simultaneously at all levels. -/
inductive Mark : Word → Nat → Nat → Prop
  | head {w : Word} {c : Column} {k : Nat} (marked : c.b = c.a) :
      Mark (c::w) k (w.length+1)
  | base {w : Word} {c : Column} {k i} (old : Mark (atCol w c.b) k i) :
      Mark (c::w) k i

/-- The carrying relation of a raw arrow is preserved across b-inheritance. -/
inductive Raw : Word → Word → Wire → Prop
  | head {w : Word} {c : Column} : Raw (c::w) (atCol w c.a) c.m
  | base {w : Word} {c : Column} {u : Word} {m}
      (old : Raw (atCol w c.b) u m) : Raw (c::w) u m

theorem mark_le {w : Word} {k i} (h : Mark w k i) : i ≤ w.length := by
  induction h with
  | head => exact Nat.le_refl _
  | @base w c k i old ih =>
    exact Nat.le_trans ih (Nat.le_succ_of_le (col_len w c.b))

theorem raw_lt {w u : Word} {m} (h : Raw w u m) : u.length < w.length := by
  induction h with
  | @head w c => exact Nat.lt_succ_of_le (col_len w c.a)
  | @base w c u m old ih =>
    exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt ih) (col_len w c.b))

/-- Travel by one raw path, starting at a marked position. At level k+1
    the second position has level k. At k=0 its value is immaterial. -/
inductive Token : Word → Nat → Nat → Nat → Word → Nat → Prop
  | own {w : Word} {k p} (mark : Mark w (k+1) p) (u : Nat) :
      Token w k p u w u
  | step {w b t : Word} {k e u i j v} {m : Wire}
      (edge : Raw w b m) (prev : Token b k e v t u)
      (first : m (k+1) e i) (second : k=0 ∨ m k v j) :
      Token w k i j t u

/-- A token with at least one raw step. -/
def Arrived (w : Word) (k i j : Nat) (t : Word) (u : Nat) : Prop :=
  ∃ b m e v, Raw w b m ∧ Token b k e v t u ∧ m (k+1) e i ∧ (k=0 ∨ m k v j)

/-- The implicit case is deliberately more generous than the actual rule.
    the old and current marks may be different, and a subset of
    the prefix diagonal plus the designated pair may be used. -/
inductive Link (w : Word) : Word → Wire → Prop
  | raw {b m} (edge : Raw w b m) : Link w b m
  | free {b m k p v u} (own : Mark w (k+1) p) (was : Arrived w k p v b u)
      (cover : ∀ l i j, m l i j → (i=j ∧ i<p) ∨ (l=k ∧ i=u ∧ j=v)) :
      Link w b m

def clip (w : Word) (h : Height) : Word :=
  match w with
  | [] => []
  | c::t => { c with h := h } :: t

@[simp] theorem clip_len (w : Word) (h : Height) : (clip w h).length = w.length := by
  cases w <;> rfl

theorem clip_h {w : Word} {h} (low : Below h (altitude w)) :
    altitude (clip w h) = h := by
  cases w with
  | nil => simp [altitude,Below] at low
  | cons => rfl

theorem raw_clip {w b : Word} {h m} (e : Raw (clip w h) b m) : Raw w b m := by
  cases w with
  | nil => cases e
  | cons c t =>
    cases e with
    | head => exact Raw.head
    | base old => exact Raw.base old

theorem mark_clip {w : Word} {h k i} (e : Mark (clip w h) k i) : Mark w k i := by
  cases w with
  | nil => cases e
  | cons c t =>
    cases e with
    | head eq => exact Mark.head eq
    | base old => exact Mark.base old

/-- Add one column to a history in which B is the selected base and C is
    the selected source. D may contain unused intermediate columns. -/
structure Add (base src dst : Word) (m : Wire) (marked : Bool) : Prop where
  longer : base.length < dst.length
  inheritRaw : ∀ {b n}, Raw dst b n → Raw base b n ∨ (b = src ∧ n = m)
  inheritMark : ∀ {k i}, Mark dst k i → Mark base k i ∨ (marked = true ∧ i = dst.length)

theorem add_column (w : Word) (c : Column) :
    Add (atCol w c.b) (atCol w c.a) (c::w) c.m (decide (c.b=c.a)) := by
  constructor
  · exact Nat.lt_succ_of_le (col_len w _)
  · intro b n e
    cases e with
    | head => exact Or.inr ⟨rfl,rfl⟩
    | base old => exact Or.inl old
  · intro k i e
    cases e with
    | head eq => exact Or.inr ⟨decide_eq_true eq,rfl⟩
    | base old => exact Or.inl old

def Diagonal (w : Word) (m : Wire) : Prop :=
  ∀ k i j, m k i j → i = j ∧ i ≤ w.length

/-- A finite succession of growth columns below the original height. -/
inductive Grows (h : Height) (c : Word) : Word → Prop
  | start : Grows h c c
  | next {b w m} (earlier : Grows h c b) (add : Add b b w m true)
      (lower : Below (altitude w) h) (diag : Diagonal b m) : Grows h c w

/-- A return can discard arbitrary pairs. It can only introduce pairs
    from one designated address to the new slot. -/
def Reverse (b w : Word) (m n : Wire) (z : Nat) : Prop :=
  ∀ k i j, n k i j → (m k j i ∧ j ≤ b.length) ∨ (i=z ∧ j=w.length)

/-- Single-column descendant relation. -/
inductive Child : Word → Word → Prop
  | grow {a w : Word} {c} (low : Below c (altitude a))
      (rows : Grows (altitude a) (clip a c) w) : Child w a
  | back {a b w : Word} {c m n z} (low : Below c (altitude a))
      (higher : Below c (altitude b)) (link : Link a b m)
      (add : Add b (clip a c) w n false) (rev : Reverse b w m n z)
      (same : altitude w = altitude b) : Child w a

end WBM.Control
