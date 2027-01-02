import Bound.GraphTests
/-! Boundedness and compatibility with condensation of the
individual label conditions. -/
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

theorem hull_test (d : Numerical W) (l : Platform W τ δ)
    (a0 : Refers W τ u) (a1 : Refers W τ v) (a2 : Refers W τ w) :
    Testable W τ (fun x => InHull (δ x) (u x) (v x) (w x)) := by
  unfold InHull
  repeat' calc_step

theorem carry_test (d : Numerical W) (l : Platform W τ δ)
    (a0 : Refers W τ u) (a1 : Refers W τ v) (a2 : Refers W τ w) (a3 : Refers W τ u₁) (a4 : Refers W τ u₂) (a5 : Refers W τ u₃) (a6 : Refers W τ u₄) :
    Testable W τ (fun x => Along (δ x) (u x) (v x) (δ x) (w x) (u₁ x) (u₂ x) (u₃ x) (u₄ x)) := by
  unfold Along
  repeat' calc_step

theorem steady_test (d : Numerical W) (l : Platform W τ δ)
    (a0 : Refers W τ u) (a1 : Refers W τ v) (a2 : Refers W τ w) :
    Testable W τ (fun x => Stable (δ x) (u x) (v x) (w x)) := by
  unfold Stable
  repeat' calc_step

theorem entryPoint_test (d : Numerical W) (l : Platform W τ δ)
    (a0 : Refers W τ u) (a1 : Refers W τ v) :
    Testable W τ (fun x => EntryPoint (δ x) (u x) (v x)) := by
  unfold EntryPoint
  repeat' first | apply steady_test d | calc_step

theorem arc_test (d : Numerical W) (l : Platform W τ δ)
    (a0 : Refers W τ u) (a1 : Refers W τ v) (a2 : Refers W τ w) (a3 : Refers W τ u₁) :
    Testable W τ (fun x => Arc (δ x) (u x) (v x) (w x) (u₁ x)) := by
  unfold Arc Similar Works
  repeat' first | apply carry_test d | calc_step

theorem strong_test (d : Numerical W) (l : Platform W τ δ)
    (a0 : Refers W τ u) (a1 : Refers W τ v) (a2 : Refers W τ w) (a3 : Refers W τ u₁) :
    Testable W τ (fun x => Strong (δ x) (u x) (v x) (w x) (u₁ x)) := by
  unfold Strong
  repeat' first | apply carry_test d | calc_step


macro "language_step" : tactic => `(tactic| first
  | with_reducible apply hull_test (by assumption)
  | with_reducible apply carry_test (by assumption)
  | with_reducible apply steady_test (by assumption)
  | with_reducible apply entryPoint_test (by assumption)
  | with_reducible apply arc_test (by assumption)
  | with_reducible apply strong_test (by assumption))

#print axioms arc_test
end GapStudy.ThreeSort.Local.Obj.BLBMS
