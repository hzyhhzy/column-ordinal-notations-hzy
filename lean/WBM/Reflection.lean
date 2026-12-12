import Labels

/-!
Stability by finite diagrams. Labels below a moving endpoint can be
compressed while fixing a prescribed lower part. The same reflection
works at every finite row. The Lean proof overestimates the required
universe by allowing a single diagram all the row facts at once.
-/
namespace Columns
open Labels

abbrev Pattern := Nat → Nat → Nat → Prop

inductive Name where
  | last
  | get (n i : Nat) (mask : Nat → Prop) (data : Pattern)
      (endpt : Name) (params : Nat → Name)

abbrev Label := O Name
abbrev Rows := Nat → Label → Label → Prop
abbrev Points := Nat → Label

def Inside (n : Nat) (x : Points) (b : Label) := ∀ i, i<n → x i < b
def Fixed (n : Nat) (x y : Points) (a : Label) :=
  ∀ i, i<n → x i < a → y i = x i

structure Keeps (L : Rows) (n : Nat) (x y : Points) (b a : Label) (k : Nat) :
    Prop where
  lt : ∀ i j, i<n → j<n → x i<x j → y i<y j
  row : ∀ r i j, i<n → j<n → L r (x i) (x j) → L r (y i) (y j)
  tip : ∀ r i, i<n → r<k → L r (x i) b → L r (y i) a

def Reflect (L : Rows) (k : Nat) (a b : Label) :=
  a<b ∧ ∀ n x, Inside n x b → ∃ y, Inside n y a ∧ Fixed n x y a ∧ Keeps L n x y b a k

/-- Shape of the tuple. The last column of the diagram treats the
    right boundary separately from all internal incidences. -/
def describe (L : Rows) (n : Nat) (x : Points) (b : Label) : Pattern
  | 0,i,j => i<n ∧ j<n ∧ x i < x j
  | r+1,i,j => i<n ∧ ((j<n ∧ L r (x i) (x j)) ∨ (j=n ∧ L r (x i) b))

def Demand (L : Rows) (n : Nat) (m : Nat → Prop) (p : Pattern)
    (b : Label) (s x : Points) : Prop :=
  Inside n x b ∧ (∀ i, i<n → m i → x i = s i) ∧ describe L n x b = p

noncomputable def pick (P : Points → Prop) : Points :=
  open Classical in if h : ∃ x, P x then Classical.choose h else fun _ => O.last

theorem pick_spec {P : Points → Prop} (h : ∃ x, P x) : P (pick P) := by
  rw [pick, dif_pos h]
  exact Classical.choose_spec h

noncomputable def name (L : Rows) : Name → Label
  | .last => O.last
  | .get n i mask p b s =>
    pick (Demand L n mask p (name L b) (fun j => name L (s j))) i

def Named (L : Rows) (a : Label) : Prop := ∃ i, name L i = a

theorem named_last (L : Rows) : Named L O.last := ⟨.last,rfl⟩

/-- The first missing label and the next present one. -/
structure Gap (L : Rows) (a b : Label) : Prop where
  lt : a<b
  right : Named L b
  initial : ∀ t, t<a → Named L t
  hole : ∀ t, t<b → Named L t → t<a

theorem gap (L : Rows) : ∃ a b, Gap L a b := by
  classical
  obtain ⟨a,na,ini⟩ := O.first (fun a => ¬ Named L a) (by
    obtain ⟨a,h⟩ := O.omitted (name L)
    exact ⟨a,fun ⟨i,e⟩ => h i e⟩)
  have al : a < O.last := by
    rcases O.tri a O.last with t | rfl | e
    · exact t
    · exact False.elim (na (named_last _))
    · exact False.elim (O.le_last _ e)
  obtain ⟨b,⟨ab,nb⟩,fst⟩ := O.first (fun b => a<b ∧ Named L b) ⟨O.last,al,named_last _⟩
  refine ⟨a,b,ab,nb,fun t u => Classical.byContradiction (ini t u),?_⟩
  intro t tb nt
  rcases O.tri t a with e | rfl | e
  · exact e
  · exact False.elim (na nt)
  · exact False.elim (fst t tb ⟨e,nt⟩)

theorem Gap.copy {L a b} (H : Gap L a b) {n x} (h : Inside n x b) (k : Nat) :
    ∃ y, Inside n y a ∧ Fixed n x y a ∧ Keeps L n x y b b k := by
  classical
  obtain ⟨nb,eb⟩ := H.right
  let m := fun i => i<n ∧ x i < a
  have nm : ∀ i, ∃ t, m i → name L t=x i := by
    intro i
    by_cases v : m i
    · obtain ⟨t,e⟩ := H.initial _ v.2
      exact ⟨t,fun _ => e⟩
    · exact ⟨.last,fun e => False.elim (v e)⟩
  let s := fun i => Classical.choose (nm i)
  let D := Demand L n m (describe L n x b) (name L nb) (fun i => name L (s i))
  have sat : D x := by
    unfold D; rw [eb]
    exact ⟨h,fun i _ z => (Classical.choose_spec (nm i) z).symm,rfl⟩
  let y := pick D
  have hy : D y := pick_spec ⟨x,sat⟩
  unfold D at hy
  rw [eb] at hy
  obtain ⟨yb,same,shape⟩ := hy
  refine ⟨y,?_,?_,?_⟩
  · intro i hi
    exact H.hole _ (yb _ hi) ⟨.get n i m (describe L n x b) nb s,rfl⟩
  · intro i hi lt
    exact (same _ hi ⟨hi,lt⟩).trans (Classical.choose_spec (nm i) ⟨hi,lt⟩)
  · constructor
    · intro i j hi hj lt
      have yes : describe L n x b 0 i j := ⟨hi,hj,lt⟩
      rw [← shape] at yes
      exact yes.2.2
    · intro r i j hi hj e
      have yes : describe L n x b (r+1) i j := ⟨hi,.inl ⟨hj,e⟩⟩
      rw [← shape] at yes
      rcases yes.2 with w | w
      · exact w.2
      · exact False.elim (Nat.ne_of_lt hj w.1)
    · intro r i hi _ e
      have yes : describe L n x b (r+1) i n := ⟨hi,.inr ⟨rfl,e⟩⟩
      rw [← shape] at yes
      rcases yes.2 with w | w
      · exact False.elim (Nat.lt_irrefl _ w.1)
      · exact w.2

end Columns
