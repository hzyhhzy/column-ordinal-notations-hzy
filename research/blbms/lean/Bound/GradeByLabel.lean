import Bound.Retained
/-! Internal induction over the earlier labels of one reading. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

variable {δ : X → Oracle D} {m n : ℕ} {U : Obj D → Obj D → Prop}
variable {F : Obj D → Obj D → Obj D → Prop}
variable {E : Engine W} {V : Obj D → Obj D → Prop}

variable {P H I : Obj D → Prop} {T₀ : Obj D → Obj D → Prop}
variable {C : Play W}
variable {Y : Type} {υ : Input D Y} {π : Y → X} {σ : Y → Obj D}
    {ξ η ζ : X → M.N} {P₀ : X → M.N → Prop}
variable {t₀ : History.TrueArithmetic M}
open OneY.PairPTO.ACA (lessIndex)
open Arith (World genuine)

open _root_.BLBMS.Numeric
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {P₁ P₂ H₁ H₂ e₁ e₂ e₃ r₁ r₂ i₁ i₂ j₁ j₂ n₁ n₂ d₁ d₂ : M.N}
    {ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : X → M.N}
variable {O O' O₁ O₂ O₃ : M.N → Obj D}

local notation "𝔸" => world D t₀

variable {f₁ f₂ i₃ i₄ j₃ j₄ k₁ k₂ k₃ m₁ m₂ : M.N}


def GradedAt (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N)
    (O : M.N → Obj D) (x : Obj D) :=
  ∀ i, live (world D t) p i → ¬last (world D t) p i → O i=x →
    Grade t Δ 3 (trim (world D t) p i) x O

theorem gradedAt_test (d : Numerical W) (s : Platform W τ δ) (p : NRead W τ ξ)
    (a : Refers W τ u) (k : Refers W τ v) (b : Refers W τ w) :
    Testable W τ (fun x => GradedAt t₀ (δ x) (ξ x) (label t₀ (ξ x) (u x) (v x)) (w x)) := by
  unfold GradedAt
  repeat' first | apply grade_test d | val_step

theorem gradedAt_plain (d : Numerical W) (s : W.has g) (v : W.has b)
    (w : W.has h) (p : M.N) :
    Plain W (OneArg D) (GradedAt t₀ (Ask g) p (label t₀ p b h)) :=
  plain4 (F:=fun g b h x => GradedAt t₀ (Ask g) p (label t₀ p b h) x)
    (fun l a k j => gradedAt_test d (.full l) (.const d p) a k j)
    (.const s) (.const v) (.const w) (Mark.id W)

theorem Ranked.earlierTrim (r : Ranked t₀ P₁ O) (l : live 𝔸 P₁ e₁)
    (u : ∀ y, mem y (O e₁) → GradedAt t₀ Δ P₁ O y) :
    EarlierGrades t₀ Δ (trim 𝔸 P₁ e₁) O := by
  intro i v n
  have s := trimRead 𝔸 r.1 l
  obtain ⟨j,k⟩ := readPrior s v n
  have t := endTrim 𝔸 r.1 l
  have m := (readOk 𝔸 s).2
  have e := (readOrder 𝔸 s v (last_live 𝔸 _ _ m t)).mpr (toLast m v n t)
  have p := readLive 𝔸 s v
  rw [k]
  exact u _ (r.ascend p l e) i p j rfl

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem inductPrefix (m : UpTo b z) (k : before h b)
    (r : Ranked t₀ P₁ (label t₀ P₁ b h))
    (step : ∀ i, live 𝔸 P₁ i → ¬last 𝔸 P₁ i →
      EarlierGrades t₀ (Ask g) (trim 𝔸 P₁ i) (label t₀ P₁ b h) →
      Grade t₀ (Ask g) 3 (trim 𝔸 P₁ i) (label t₀ P₁ b h i) (label t₀ P₁ b h)) :
    EarlierGrades t₀ (Ask g) P₁ (label t₀ P₁ b h) := by
  have f := label_end t₀ P₁ b h
  have v := R₀.reach m
  have K : ∀ x, UpTo x b → GradedAt t₀ (Ask g) P₁ (label t₀ P₁ b h) x := by
    refine strong_level (r.endAdmit f) v
      (gradedAt_plain R₀.numbers R₀.table v (Scope.lower v k) P₁) ?_
    rintro _ _ ih i l n rfl
    exact step i l n (r.earlierTrim l ih)
  exact fun i l n => K _ (.inl (r.below f l n)) _ l n rfl
end Room

#print axioms Room.inductPrefix
end GapStudy.ThreeSort.Local.Obj.BLBMS
