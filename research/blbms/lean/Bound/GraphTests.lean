import Bound.NTests
import Bound.Numeric
/-! Reading the same lifted atoms inside the bounded tests. -/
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

open _root_.BLBMS.Logic (Present)
variable {U₀ V₀ : Type} [Primcodable U₀] [Primcodable V₀]

theorem NRead.check (d : Numerical W) {P : U₀ → Prop} {p : Present P}
    (n : NRead W τ ξ) :
    Testable W τ (fun x => readP p (world D t₀) (ξ x)) :=
  NRead.relation (f:=fun A i _ => readP p A i) (t₀:=t₀) d
    (fun _ _ _ m _ => p.defn m) n n

theorem NRead.applyF (d : Numerical W) {f : U₀ → V₀} {h : Primrec f}
    (n : NRead W τ ξ) :
    NRead W τ (fun x => readF h (world D t₀) (ξ x)) :=
  NRead.arrow d (f:=readF h) (t₀:=t₀) (fun _ _ l => formF l) n

macro "graph_step" : tactic => `(tactic| first
  | assumption
  | with_reducible apply NRead.check (by assumption)
  | with_reducible apply NRead.applyF (by assumption)
  | num_step)

example (d : Numerical W) (r : NRead W τ ξ) :
    Testable W τ (fun x => ∀ i, live (world D t₀) (ξ x) i →
      ok (world D t₀) (trim (world D t₀) (ξ x) i)) := by
  repeat' graph_step

#print axioms NRead.check
end GapStudy.ThreeSort.Local.Obj.BLBMS
