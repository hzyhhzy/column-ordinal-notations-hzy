import BLBMS.Rules

namespace BLBMS
set_option autoImplicit false

/-! Real completion. The request i is replaced by a fresh star with
the transported height of d, followed by the original request.
Existing goal names move with their vertices. -/

def bump (i w : Nat) (z : Cell) : Cell :=
  if z.column || z.goal < i then z
  else {z with goal := z.goal + w}

structure Fill where
  a : Graph
  i : Nat
  t : Nat
  r : Nat
  d : Nat
  deriving Repr

def fillData (a : Graph) (i : Nat) : Fill :=
  ⟨a,i,owner a i,parent a i,scan a i⟩

namespace Fill

def width (f : Fill) := past f.a f.d - f.d

def shift (f : Fill) (x : Nat) : Nat :=
  if x < f.r then x
  else if x == f.r then f.t
  else if f.d ≤ x then f.i + (x - f.d)
  else matchAt f.a f.r f.t f.i x

def move (f : Fill) : Cell → Cell :=
  let r := (cell f.a f.i).addr
  let dist := (visible f.a f.t).length - r
  let deep := (cell f.a f.i).depth - (cell f.a f.d).depth
  carry r dist deep 1 f.shift

def fresh (f : Fill) : Cell :=
  let z := cell f.a f.i
  head z.depth z.addr true f.d

def block (f : Fill) : Graph :=
  f.fresh :: (part f.a (f.d+1) (past f.a f.d)).map f.move

def output (f : Fill) : Graph :=
  f.a.take f.i ++ (f.block ++ (f.a.drop f.i).map (bump f.i f.width))

def place (f : Fill) (xs : Graph) : Graph :=
  xs.take f.i ++ (f.block ++ (xs.drop f.i).map (bump f.i f.width))

/-- Test needed at a missing partner.  The old donor must be a head
strictly before the goal in the parent. -/
def allowed (f : Fill) : Bool :=
  let g := (cell f.a f.i).goal
  f.d != f.r && (g == f.r || f.d < g) && past f.a f.d ≤ f.t

theorem frozen (f : Fill) (h : f.i ≤ f.a.length) :
    f.output.take f.i = f.a.take f.i := by
  have e : (f.a.take f.i).length = f.i := by simp [Nat.min_eq_left h]
  rw [output, List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]

theorem longer (f : Fill) : f.a.length < f.output.length := by
  simp only [output, block, List.length_append, List.length_take, List.length_map,
    List.length_drop, List.length_cons]
  omega

end Fill

def disagrees (a : Graph) (i : Nat) : Bool :=
  let b := a.take (i+1)
  let z := cell b i
  !z.column && scan (forScan (b.take i) z) i != z.goal

def mismatch (a : Graph) : Option Nat :=
  (List.range a.length).find? (disagrees a)

/-- All donor material must precede the request column. The local
scan needs no later data, including no later brothers of an ancestor. -/
def request (a : Graph) (i : Nat) :=
  let b := a.take (i+1)
  -- The scan ignores the current goal. The test for an insert must
  -- still compare the donor with the *specified* goal at this position.
  { fillData b i with d := scan (forScan (b.take i) (cell b i)) i }

theorem request_goal {a : Graph} {i : Nat} (l : i < a.length) :
    (cell (request a i).a i).goal = (cell a i).goal := by
  change (cell (a.take (i+1)) i).goal = _
  simp [cell,l]

inductive Check where
  | done
  | insert (b : Graph)
  | reject
  deriving Repr, DecidableEq

def check (a : Graph) : Check :=
  match mismatch a with
  | none => .done
  | some i =>
    let f := request a i
    if f.allowed then .insert (f.place a) else .reject

/-- Fuel counts insertions, never an expansion index.
The mathematical relation below quantifies over all fuel bounds. -/
def complete : Nat → Graph → Option Graph
  | 0, a => if check a = .done then some a else none
  | n+1, a =>
    match check a with
    | .done => some a
    | .insert b => complete n b
    | .reject => none

def Complete (a b : Graph) : Prop := ∃ fuel, complete fuel a = some b

theorem complete_mono {a b : Graph} {n m : Nat} (h : complete n a = some b)
    (l : n ≤ m) : complete m a = some b := by
  induction n generalizing m a with
  | zero =>
    simp only [complete] at h
    split at h
    · rename_i q
      cases m <;> simp only [complete, q, if_true] <;> exact h
    · contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [complete] at h ⊢
      split at h
      · exact h
      · exact ih h (by omega)
      · contradiction

theorem Complete.unique {a b c : Graph} (h : Complete a b) (k : Complete a c) : b = c := by
  obtain ⟨n,e⟩ := h
  obtain ⟨m,f⟩ := k
  have x := complete_mono e (Nat.le_max_left n m)
  have y := complete_mono f (Nat.le_max_right n m)
  exact Option.some.inj (x.symm.trans y)

theorem Complete.of_done {a : Graph} (h : check a = .done) : Complete a a :=
  ⟨0, by simp [complete, h]⟩

theorem Complete.of_insert {a b c : Graph} (h : check a = .insert b) (k : Complete b c) :
    Complete a c := by
  obtain ⟨n,p⟩ := k
  exact ⟨n+1, by simp [complete,h,p]⟩

theorem Complete.done {a b : Graph} (h : Complete a b) : check b = .done := by
  obtain ⟨n,k⟩ := h
  induction n generalizing a with
  | zero =>
    simp only [complete] at k
    split at k
    · cases k; assumption
    · contradiction
  | succ n ih =>
    simp only [complete] at k
    split at k
    · cases k; assumption
    · exact ih k
    · contradiction

/-- Before inspecting a new input the original expansion erases the
rightmost branch of stars.  Its final comparison ignores all stars. -/
def normalize (a : Graph) := inspect (canon a)

/-- The source's structural validation.  A positive depth has a
parent at exactly the previous depth.  Each head address must be
in the earlier visible scope of the column that owns the head. -/
def inScope (a : Graph) : Bool :=
  (List.range a.length).all fun i =>
    let z := cell a i
    (z.depth == 0 || (cell a (owner a i)).depth+1 == z.depth) &&
    (z.column || z.addr < (visible a (owner a i)).length)

/-- In the ordinary loop an ancestor root with an empty right part
is an error, not a completed step. Index zero never enters the loop. -/
def readable (a : Graph) (n : Nat) : Bool :=
  let v := a.length-1
  let r := parent a v
  inScope a && (n == 0 || (cell a v).column || (cell a v).goal != r ||
    past a r ≤ owner a v)

def evalFS (fuel : Nat) (a : Graph) (n : Nat) : Option Graph :=
  (complete fuel (rawFS (normalize a) n)).map canon

def Input (a : Graph) (n : Nat) : Prop := a ≠ [] ∧ readable (normalize a) n

/-- A nonzero step uses a natural expansion index and a finite
certificate for exactly the forced insertions of the completion pass. -/
def Next (a : Graph) (n : Nat) (b : Graph) : Prop :=
  Input a n ∧ ∃ u, Complete (rawFS (normalize a) n) u ∧ b = canon u

def Step (b a : Graph) : Prop := ∃ n, Next a n b

theorem Next.unique {a b c : Graph} {n : Nat} (p : Next a n b) (q : Next a n c) :
    b = c := by
  obtain ⟨_,x,h,rfl⟩ := p
  obtain ⟨_,y,k,rfl⟩ := q
  rw [h.unique k]

theorem Next.iff_eval {a b : Graph} {n : Nat} :
    Next a n b ↔ Input a n ∧ ∃ fuel, evalFS fuel a n = some b := by
  simp only [Next,Complete,evalFS,Option.map_eq_some_iff]
  constructor
  · rintro ⟨p,u,⟨k,h⟩,rfl⟩
    exact ⟨p,k,u,h,rfl⟩
  · rintro ⟨p,k,u,h,rfl⟩
    exact ⟨p,u,⟨k,h⟩,rfl⟩

inductive Path (a : Graph) : Graph → Prop
  | here : Path a a
  | next {b c : Graph} : Path a b → Step c b → Path a c

/-- The domain excludes the formal limit and includes zero. -/
def Standard (a : Graph) : Prop := ∃ n, Path (start n) a

abbrev Term := {a : Graph // Standard a}

def prior (a b : Term) : Prop := Less a.val b.val

theorem standard_seed (n : Nat) : Standard (start n) := ⟨n,.here⟩

theorem standard_step {a b : Graph} (ha : Standard a) (ab : Step b a) : Standard b := by
  obtain ⟨n,p⟩ := ha
  exact ⟨n,p.next ab⟩

theorem zero_no_step (b : Graph) : ¬Step b [] := by
  rintro ⟨_,p⟩
  exact p.1.1 rfl

end BLBMS
