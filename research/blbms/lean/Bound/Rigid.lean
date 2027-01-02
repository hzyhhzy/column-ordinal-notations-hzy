import Bound.AgreeOn
/-! The active values of a legal completion are uniquely forced by the retained values. -/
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


theorem Hole.forced (H₀ : Hole 𝔸 d₁ P₁ i₁ i₂) (F : fit 𝔸 d₁ P₂ H₁ P₁)
    (L₀ : Legal t₀ Δ P₁ O)
    (v : Legal t₀ Δ P₁ O') (k : AgreeOn t₀ d₁ P₁ i₁ O O') :
    atLabel t₀ O i₁ = atLabel t₀ O' i₁ := by
  have a := L₀.2.2 i₂ H₀.later.1 H₀.right
  have b := v.2.2 i₂ H₀.later.1 H₀.right
  have u := atOwner 𝔸 H₀.valid H₀.head
  have h := directStar 𝔸 H₀.valid H₀.head H₀.star
  rw [←H₀.same] at u
  rw [←H₀.parent] at h

  have f := a.1.2 _ u H₀.lt _ h
  have g := b.1.2 _ u H₀.lt _ h

  have c := liveSite 𝔸 H₀.finish.1
  have d := liveSite 𝔸 H₀.later.1
  have z : ∀ l, live 𝔸 P₁ (startE 𝔸 l) → Active 𝔸 d₁ P₁ i₁ (startE 𝔸 l) := by
    intro l m
    refine ⟨m,?_⟩
    rw [startVertex 𝔸]
    exact (chooseBase 𝔸 (n:=i₁) F m)
  rw [goalSite 𝔸 H₀.valid H₀.right] at c
  rw [headSite 𝔸 H₀.right] at d
  unfold baseLabel atLabel at g
  rw [←k _ (z _ c),←k _ (z _ d),←k _ H₀.finish.active,←k _ H₀.later.active,
    ←k _ H₀.start.active] at g
  exact (Similar.compare a.1.1 f g).1.mp rfl

def RigidAt (t : History.TrueArithmetic M) (p : M.N) (O O' : M.N → Obj D) (i : M.N) :=
  ∀ e, live (world D t) p e → vertex (world D t) e = i → O e=O' e

theorem rigid_test (d : Numerical W) (p : NRead W τ ξ) (i : NRead W τ η) (b : Refers W τ u)
    (h : Refers W τ v) (a : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun x => RigidAt t₀ (ξ x)
      (label t₀ (ξ x) (u x) (v x)) (label t₀ (ξ x) (w x) (u₁ x)) (η x)) := by
  unfold RigidAt
  repeat' val_step

theorem rigid_plain (d : Numerical W) (l : W.has b) (m : W.has h) (u : W.has a) (v : W.has k) :
    Plain W (OneArg D) (fun i => RigidAt t₀ P₁
      (label t₀ P₁ b h) (label t₀ P₁ a k) (getNat i)) :=
  plain5 (F:=fun b h a k i => RigidAt t₀ P₁
    (label t₀ P₁ b h) (label t₀ P₁ a k) (getNat i))
    (fun r s t q i => rigid_test d (.const d P₁) (.number d i) r s t q)
    (Mark.const l) (Mark.const m) (Mark.const u) (Mark.const v) (Mark.id W)

#print axioms Hole.forced
#print axioms rigid_plain
end GapStudy.ThreeSort.Local.Obj.BLBMS
