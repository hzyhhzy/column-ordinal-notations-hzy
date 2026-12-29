import Bound.Consistency
import ZThree.SkolemOp
/-! The evaluation channel. A code for the column parameter, a term
and its value must fit below the endpoint. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem tag_injective)

theorem _root_.GapStudy.ThreeSort.Local.Obj.Admits.ord (h : Admits a) : Ordinal a := h.1.1

theorem _root_.GapStudy.ThreeSort.Local.Obj.Admits.lt (h : Admits a) (m : Here x) : before x a :=
  Obj.trans (earlier m) (earlier h.2)

theorem _root_.GapStudy.ThreeSort.Local.Obj.Admits.pack (h : Admits a) (s : before x a) (t : before y a) :
    before (pair x y) a := by
  obtain ⟨A,rfl⟩ := all_ordinals h.ord
  have l := (limit_iff _).mp h.1
  exact (before_ordinal _ _).mpr (in_pair l ((before_ordinal _ _).mp s)
    ((before_ordinal _ _).mp t))

def Triple (z x y w : Obj D) :=
  ∃ v, before v z ∧ z=pair x v ∧ v=pair y w

theorem triple_iff : Triple z x y p ↔ z=pair x (pair y p) := by
  constructor
  · rintro ⟨_,_,rfl,rfl⟩; rfl
  rintro rfl
  exact ⟨_,(before_pair _ _).2,rfl,rfl⟩

theorem triple_test (h : Refers W τ u) (l : Refers W τ v) (m : Refers W τ w)
    (j : Refers W τ u₁) : Testable W τ (fun x => Triple (u x) (v x) (w x) (u₁ x)) := by
  unfold Triple; bounded_test

theorem tag_test (d : Numerical W) (n : ℕ) : Refers W τ (fun _ => tag D n) := .nat d _

def Run (Δ : Oracle D) (b p i x : Obj D) :=
  ∃ z, before z b ∧ Triple z p i x ∧ Δ b (tag D 0) z

theorem run_iff : Run Δ b p i x ↔
    before (pair p (pair i x)) b ∧ Δ b (tag D 0) (pair p (pair i x)) := by
  simp only [Run,triple_iff]
  exact ⟨by rintro ⟨_,l,rfl,q⟩;exact ⟨l,q⟩,fun t => ⟨_,t.1,rfl,t.2⟩⟩

theorem Run.packed (q : Run Δ b p i x) : before (pair p (pair i x)) b :=
  (run_iff.mp q).1

theorem Run.low (q : Run Δ b p i x) : before x b :=
  Obj.trans (before_pair _ _).2 (Obj.trans (before_pair _ _).2 q.packed)

theorem Run.column (q : Run Δ b p i x) : before p b :=
  Obj.trans (before_pair _ _).1 q.packed

theorem Run.code (q : Run Δ b p i x) : before i b :=
  Obj.trans (before_pair _ _).1 (Obj.trans (before_pair _ _).2 q.packed)

theorem run_test (d : Numerical W) (m : Refers W τ u) (l : Refers W τ v)
    (t : Refers W τ w) (k : Refers W τ u₁) (j : Refers W τ u₂) :
    Testable W τ (fun x => Run (Ask (u x)) (v x) (w x) (u₁ x) (u₂ x)) := by
  unfold Run
  repeat' first | apply ask_test | apply triple_test | apply tag_test d | bounded_step

theorem Recipe.Records.run (p₀ : L.Records G z g) (q₀ : L.Records G c h)
    (d : Numerical W) (s : W.has g) (t : W.has h) (l : W.has z)
    (o : Ordinal z) (v : Ordinal c) (m : mem b z ∨ b=z) (w : mem b c ∨ b=c) :
    Run (Ask g) b p i x ↔ Run (Ask h) b p i x := by
  rw [run_iff,run_iff]
  exact and_congr_right (p₀.agree q₀ d s t l o v m w (tag_mem _ _) _)

def Systematic (L : Recipe W) (G : Obj D) :=
  ∀ ⦃g z⦄, W.has g → W.has z → Ordinal z → L.Records G z g →
    ∀ ⦃b p i x y⦄, Admits b → Admits p → mem p b → before i p → (mem b z ∨ b=z) →
      Run (Ask g) b p i x → Run (Ask g) b p i y → x=y

def PersistentRun (L : Recipe W) (G : Obj D) :=
  ∀ ⦃g z⦄, W.has g → W.has z → Ordinal z → L.Records G z g →
    ∀ ⦃a b p i x⦄, Admits a → Admits b → Admits p → mem p a →
      before i p → mem a b → (mem b z ∨ b=z) →
      Run (Ask g) a p i x → Run (Ask g) b p i x

def Stable (Δ : Oracle D) (p c b : Obj D) :=
  Admits c ∧ mem p c ∧ mem c b ∧ ∀ i, before i p →
    ∀ x, before x b → (Run Δ c p i x ↔ Run Δ b p i x)

theorem stable_test (d : Numerical W) (g : Refers W τ u) (a : Refers W τ v)
    (b : Refers W τ w) (c : Refers W τ u₁) :
    Testable W τ (fun x => Stable (Ask (u x)) (v x) (w x) (u₁ x)) := by
  unfold Stable
  repeat' first | apply run_test d | apply Refers.admits d | bounded_step

end GapStudy.ThreeSort.Local.Obj.BLBMS
