import Bound.SimpleEnd
import Bound.FrontLaws
/-! It suffices to check earlier columns, the new base and the old heads. -/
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


def SameBelow (t : History.TrueArithmetic M) (p r : M.N) (O U : M.N → Obj D) :=
  ∀ e, live (world D t) p e → precedes (world D t) p e (startE (world D t) r) → O e=U e

theorem frontMap (f : fit 𝔸 d₁ P₁ H₁ P₂) (l : Ranked t₀ P₁ O)
    (J : Shift (engine W t₀) g (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b (cutBase t₀ d₁ O))
    (k : SameBelow t₀ P₁ (source 𝔸 d₁) O O')
    (v : baseLabel t₀ O' (tip 𝔸 H₁)=q)
    (u : ∀ i, headsAt 𝔸 P₁ (source 𝔸 d₁) i → M.pred lessIndex i (leftCut 𝔸 d₁) →
      Sends (Ask g) (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b
        (atLabel t₀ O i) (atLabel t₀ O' (send 𝔸 d₁ i))) :
    MapsAhead t₀ (Ask g) d₁ P₁ O O' (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b := by
  intro e m
  rcases frontSplit 𝔸 f m.1 m.2 with h|rfl|⟨j,rfl,p,r⟩
  · rw [frontSame 𝔸 f m.1 h,←k _ m.1 h]
    exact J.fixed (Obj.earlier (l.ascend m.1 (sourceLive f) h))
  · rw [pushStart 𝔸,(fitTip 𝔸 f).2,←(fitTip 𝔸 f).1]
    exact v.symm ▸ J.arg
  rw [pushSlot 𝔸]; exact u _ p r

theorem WordTest.ofLabels {σ₀ : Ending}
    (r : ∀ p h, before h b → σ₀.onFrame 𝔸 p → Legal t₀ Δ p (label t₀ p b h) →
      EarlierGrades t₀ Δ p (label t₀ p b h) → Live D G (word 𝔸 p)) :
    WordTest t₀ G Δ σ₀ b := by
  rintro p O ⟨h,v,k⟩ e l q
  exact r p h v e (l.congr k) (q.congr l.1.1 k.prior)

#print axioms frontMap
end GapStudy.ThreeSort.Local.Obj.BLBMS
