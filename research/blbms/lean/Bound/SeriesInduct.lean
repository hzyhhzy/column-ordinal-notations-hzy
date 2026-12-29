import Bound.Series
import Bound.StarTest
/-! Internal induction on a coded list of completed splice steps. -/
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


variable {B₀ : M.N → Prop} {T₁ : M.N → M.N → Prop}

theorem stage_read (d : Numerical W) (w : M.N) (l : NRead W τ ξ) :
    NRead W τ (fun i => stage 𝔸 w (ξ i)) := by
  have v := NRead.const (τ:=τ) d w
  repeat' graph_step

theorem keyGuard (d : Numerical W) (k : M.N) (l : NRead W τ ξ) :
    Testable W τ (fun i => ¬M.pred lessIndex k (ξ i)) := by
  have v := NRead.const (τ:=τ) d k
  repeat' graph_step

theorem seriesInduct (d : Numerical W) (s : Series 𝔸 T₁ P₁ P₂)
    (t : ∀ w, Plain W (OneArg D) (fun x => B₀ (stage 𝔸 w (getNat x))))
    (start : B₀ P₁) (step : ∀ i j, T₁ i j → B₀ i → B₀ j) : B₀ P₂ := by
  obtain ⟨w,k,rfl,rfl,u⟩ := s
  have h : ∀ i, ¬M.pred lessIndex k i → B₀ (stage 𝔸 w i) := by
    refine internal_induct (B₀:=fun i => ¬M.pred lessIndex k i → B₀ (stage 𝔸 w i))
      d ((keyGuard d k (.number d (Refers.one W))).plain.imp (t w)) (fun _ => start) ?_
    intro i ih e
    have g : ¬(M.pred lessIndex k i ∨ k=i) := mt (below_succ D k i).mpr e
    have j := not_or.mp g
    exact step _ _ (u _ (((indexNot 𝔸).mp j.1).resolve_left j.2)) (ih j.1)
  exact h k (indexSelf 𝔸 (i:=k))

#print axioms seriesInduct
end GapStudy.ThreeSort.Local.Obj.BLBMS
