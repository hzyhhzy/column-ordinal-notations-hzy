import Bound.Measure
import ZThree.RankOrder
import ZThree.SetRecursion
/-! A bounded table, ordered by the endpoint followed by a finite slot.
A row only sees membership tests at strictly earlier coordinates. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

abbrev Oracle (D : Basis M) := Obj D → Obj D → Obj D → Prop

def Ask (g b i x : Obj D) :=
  ∃ k, before k g ∧ k=pair b i ∧ ∃ y, before y g ∧ At g k y ∧ mem x y

def Prior (b i c j : Obj D) := (mem c b ∨ c=b ∧ mem j i) ∧ Here j

def Window (g b i : Obj D) : Oracle D := fun c j x =>
  Prior b i c j ∧ before x c ∧ Ask g c j x

structure Recipe (W : Scope D) where
  run : Obj D → Oracle D → Obj D → Obj D → Obj D → Prop
  check : ∀ {X : Type} {τ : Input D X} {G g b i x : X → Obj D},
    Numerical W → Refers W τ G → Refers W τ g → Refers W τ b → Refers W τ i → Refers W τ x →
    Testable W τ (fun z => run (G z) (Window (g z) (b z) (i z)) (b z) (i z) (x z))

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

theorem ask_iff : Ask g b i x ↔ ∃ y, At g (pair b i) y ∧ mem x y := by
  constructor
  · rintro ⟨_,_,rfl,y,_,m,l⟩
    exact ⟨y,m,l⟩
  rintro ⟨y,m,l⟩
  exact ⟨_,m.bounds.1,rfl,y,m.bounds.2,m,l⟩

theorem ask_test (p : Refers W τ u) (q : Refers W τ v) (r : Refers W τ w)
    (s : Refers W τ u₁) : Testable W τ (fun x => Ask (u x) (v x) (w x) (u₁ x)) := by
  unfold Ask; bounded_test

theorem prior_test (d : Numerical W) (p : Refers W τ u) (q : Refers W τ v)
    (r : Refers W τ w) (s : Refers W τ u₁) :
    Testable W τ (fun x => Prior (u x) (v x) (w x) (u₁ x)) := by
  unfold Prior Here; bounded_test

theorem window_test (d : Numerical W) (p : Refers W τ u) (q : Refers W τ v)
    (r : Refers W τ w) (s : Refers W τ u₁) (h : Refers W τ u₂) (m : Refers W τ u₃) :
    Testable W τ (fun x => Window (u x) (v x) (w x) (u₁ x) (u₂ x) (u₃ x)) :=
  (prior_test d q r s h).and ((m.before s).and (ask_test p s h m))

theorem Prior.clock (p : Prior b i c j) (o : Ordinal z) (u : mem b z ∨ b=z) :
    mem (pair c j) (Clock z) ∧ Earlier (pair c j) (pair b i) := by
  refine ⟨mem_clock.mpr ⟨?_,p.2⟩,(lex_pair _ _).mpr p.1⟩
  rcases p.1 with m|⟨rfl,_⟩
  · rcases u with l|rfl
    · exact .inl (o.1 _ l _ m)
    exact .inl m
  exact u

theorem aligned_window (o : Ordinal z) (u : mem b z ∨ b=z)
    (e : Align (Clock z) Earlier (pair b i) g h) : Window g b i = Window h b i := by
  funext c j y
  apply propext
  refine and_congr_right fun m => and_congr Iff.rfl ?_
  obtain ⟨p,q⟩ := m.clock o u
  rw [ask_iff,ask_iff]
  exact exists_congr fun _ => and_congr (e _ p q _) Iff.rfl

namespace Recipe

def Body (L : Recipe W) (G g b i x : Obj D) :=
  L.run G (Window g b i) b i x

def Row (L : Recipe W) (G g b i y : Obj D) :=
  (∀ x, mem x y → before x b ∧ L.Body G g b i x) ∧
  (∀ x, before x b → L.Body G g b i x → mem x y)

def Next (L : Recipe W) (G g k y : Obj D) :=
  ∃ b, before b k ∧ ∃ i, before i k ∧ k=pair b i ∧ L.Row G g b i y

def Accurate (L : Recipe W) (G g b : Obj D) :=
  ∀ i, Here i → ∀ x, before x b → (Ask g b i x ↔ L.Body G g b i x)

def Records (L : Recipe W) (G z g : Obj D) :=
  (∀ b, mem b z → L.Accurate G g b) ∧ L.Accurate G g z

theorem row_test (L : Recipe W) (d : Numerical W) (a : Refers W τ u) (l : Refers W τ v)
    (r : Refers W τ w) (s : Refers W τ u₁) (h : Refers W τ u₂) :
    Testable W τ (fun x => L.Row (u x) (v x) (w x) (u₁ x) (u₂ x)) := by
  unfold Row Body
  repeat' first | apply L.check d | bounded_step

theorem next_test (L : Recipe W) (d : Numerical W) (a : Refers W τ u) (l : Refers W τ v)
    (r : Refers W τ w) (s : Refers W τ u₁) :
    Testable W τ (fun x => L.Next (u x) (v x) (w x) (u₁ x)) := by
  unfold Next
  repeat' first | apply L.row_test d | bounded_step

theorem accurate_test (L : Recipe W) (d : Numerical W) (a : Refers W τ u)
    (l : Refers W τ v) (r : Refers W τ w) :
    Testable W τ (fun x => L.Accurate (u x) (v x) (w x)) := by
  unfold Accurate Here Body
  repeat' first | apply L.check d | apply ask_test | bounded_step

theorem records_test (L : Recipe W) (d : Numerical W) (a : Refers W τ u)
    (l : Refers W τ v) (r : Refers W τ w) :
    Testable W τ (fun x => L.Records (u x) (v x) (w x)) := by
  unfold Records
  repeat' first | apply L.accurate_test d | bounded_step

end Recipe
end GapStudy.ThreeSort.Local.Obj.BLBMS
