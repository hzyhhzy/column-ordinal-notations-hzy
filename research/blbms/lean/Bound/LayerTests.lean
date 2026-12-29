import Bound.Layer
/-! Bounded syntax for the partial legality test and for induction along a ray. -/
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

variable {B₁ B₂ Z₀ : Obj D → Obj D → Prop} {A₁ A₂ : M.N → Obj D → Prop}
    {B₀ : M.N → Prop}


theorem increasing_test (d : Numerical W) (m : NRead W τ ξ) (p : NRead W τ η) (n : NRead W τ ζ)
    (b : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Increasing t₀ (ξ x) (η x) (ζ x)
      (label t₀ (η x) (u x) (v x))) := by
  unfold Increasing Active chosen
  repeat' ord_step

theorem corners_test (d : Numerical W) (s : Platform W τ δ)
    (m : NRead W τ ξ) (p : NRead W τ η) (n : NRead W τ ζ)
    (b : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Corners t₀ (δ x) (ξ x) (η x) (ζ x)
      (label t₀ (η x) (u x) (v x))) := by
  unfold Corners FixedSlot Active chosen baseLabel atLabel
  repeat' ord_step

theorem tied_test (d : Numerical W) (s : Platform W τ δ)
    (m : NRead W τ ξ) (p : NRead W τ η) (n : NRead W τ ζ)
    (b : Refers W τ u) (h : Refers W τ v) (j : NRead W τ ξ₁) :
    Testable W τ (fun x => Tied t₀ (δ x) (ξ x) (η x) (ζ x)
      (label t₀ (η x) (u x) (v x)) (ξ₁ x)) := by
  unfold Tied Routed Partners Sends chosen baseLabel atLabel
  repeat' ord_step

theorem layer_test (d : Numerical W) (s : Platform W τ δ)
    (m : NRead W τ ξ) (p : NRead W τ η) (n : NRead W τ ζ)
    (b : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Layer t₀ (δ x) (ξ x) (η x) (ζ x)
      (label t₀ (η x) (u x) (v x))) := by
  unfold Layer
  repeat' first | apply increasing_test d | apply corners_test d | apply tied_test d | graph_step

theorem reachable_test (d : Numerical W) (s : Platform W τ δ)
    (m : NRead W τ ξ) (p : NRead W τ η) (n : NRead W τ ζ)
    (b : Refers W τ u) (h : Refers W τ v) (j : NRead W τ ξ₁) :
    Testable W τ (fun x => Reachable t₀ (δ x) (ξ x) (η x) (ζ x)
      (label t₀ (η x) (u x) (v x)) (ξ₁ x)) := by
  unfold Reachable FixedSlot Routed Partners Sends chosen baseLabel atLabel
  repeat' ord_step

theorem reachable_plain (d : Numerical W) (s : W.has g) (v : W.has b) (w : W.has h)
    (i p n : M.N) : Plain W (OneArg D) (fun e =>
      Reachable t₀ (Ask g) i p n (label t₀ p b h) (getNat e)) :=
  plain4 (F:=fun g b h e => Reachable t₀ (Ask g) i p n (label t₀ p b h) (getNat e))
    (fun l a k j => reachable_test d (.full l) (.const d i) (.const d p) (.const d n)
      a k (.number d j))
    (Mark.const s) (Mark.const v) (Mark.const w) (Mark.id W)

#print axioms layer_test
#print axioms reachable_plain
end GapStudy.ThreeSort.Local.Obj.BLBMS
