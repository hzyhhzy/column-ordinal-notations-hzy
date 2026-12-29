import Bound.InsertMark
/-! Relabelling outside the selected events has no effect on a layer or the calculation of the next star. -/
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


def AgreeOn (t : History.TrueArithmetic M) (d p n : M.N) (O O' : M.N → Obj D) :=
  ∀ i, Active (world D t) d p n i → O i=O' i

theorem Increasing.congr (r : Increasing t₀ d₁ P₁ n₁ O) (f : AgreeOn t₀ d₁ P₁ n₁ O O') :
    Increasing t₀ d₁ P₁ n₁ O' := by
  refine ⟨r.1,r.2.1,r.2.2.1,?_,?_⟩
  · intro i l
    rw [←f _ l]
    exact r.admissibleAt l
  intro i l j h
  rw [←f _ l,←f _ h]
  exact r.ascend l h

theorem Layer.congr (L₀ : Layer t₀ Δ d₁ P₁ n₁ O) (f : AgreeOn t₀ d₁ P₁ n₁ O O') :
    Layer t₀ Δ d₁ P₁ n₁ O' := by
  have r := L₀.1
  refine ⟨r.congr f,?_,?_⟩
  · intro i l j m t
    unfold baseLabel atLabel
    rw [←f _ (r.site l.1),←f _ l.active,←f _ m]
    exact L₀.2.1 i l j m t
  intro i l g
  have a := L₀.2.2 i l g
  have d : FixedSlot 𝔸 d₁ P₁ n₁ (destOf 𝔸 P₁ i) :=
    ⟨goalLive 𝔸 r.1 l.1 g,a.1.1⟩
  have u := r.site d.1
  rw [goalSite 𝔸 r.1 g] at u
  unfold Tied Routed Partners atLabel baseLabel
  rw [←f _ l.active,←f _ (r.owner l.1 g),←f _ d.active,←f _ u]
  refine ⟨⟨a.1.1,a.1.2.1,?_⟩,a.2⟩
  intro k b h t y m
  obtain ⟨j,w⟩ := a.1.2.2 k b h t y m
  have q : FixedSlot 𝔸 d₁ P₁ n₁ k := ⟨friendLive 𝔸 r.1 l.1 g h,b⟩
  have v : FixedSlot 𝔸 d₁ P₁ n₁ y := ⟨starsLive 𝔸 r.1 q.1 m,j⟩
  rw [←f _ q.active,←f _ v.active]
  exact ⟨j,w⟩

namespace Hole
variable (H₀ : Hole (world D t₀) d₁ P₁ i₁ i₂) (L₀ : Layer t₀ (Ask g) d₁ P₁ i₁ O)
    (Y₀ : InsertAt W t₀ g P₁ i₁ i₂ O y)
include H₀ L₀ Y₀

theorem unchanged (f : AgreeOn t₀ d₁ P₁ i₁ O O') :
    InsertAt W t₀ g P₁ i₁ i₂ O' y := by
  have u := L₀.1.site H₀.start.1
  rw [H₀.origin] at u
  unfold InsertAt baseLabel atLabel
  rw [←f _ u,←f _ H₀.start.active,←f _ H₀.finish.active,←f _ (L₀.1.owner H₀.present H₀.head),
      ←f _ H₀.later.active]
  exact Y₀
end Hole

#print axioms Layer.congr
#print axioms Hole.unchanged
end GapStudy.ThreeSort.Local.Obj.BLBMS
