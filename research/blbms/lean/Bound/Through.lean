import Bound.RightSide
import Bound.StarPaths
/-! Map the new mark from an older column using the donor chain of the immediate right witness. -/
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


namespace Hole
variable (H₀ : Hole (world D t₀) d₁ P₁ i₁ i₂) (L₀ : Layer t₀ (Ask g) d₁ P₁ i₁ O)
    (Y₀ : InsertAt W t₀ g P₁ i₁ i₂ O y)
include H₀ L₀ Y₀

theorem through (f : ∀ i, Reachable t₀ (Ask g) d₁ P₁ i₁ O i)
    (w : ray 𝔸 P₁ i₂ r₁ k₁) (u : M.pred lessIndex r₁ (ownerOf 𝔸 P₁ i₁))
    (h : stars 𝔸 P₁ i₁ r₁ j₁) :
    chosen 𝔸 d₁ P₁ i₁ k₁ ∧ chosen 𝔸 d₁ P₁ i₁ j₁ ∧
    Sends (Ask g) (baseLabel t₀ O r₁) (atLabel t₀ O k₁)
      (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) (atLabel t₀ O i₂) (atLabel t₀ O j₁) y := by
  have s := H₀.valid
  by_cases e : r₁ = parentOf 𝔸 P₁ i₁
  · subst r₁
    rw [←H₀.parent] at w
    rw [(rayParent 𝔸 s H₀.right w).1,(rayParent 𝔸 s H₀.head (asRay 𝔸 h)).1]
    exact ⟨H₀.finish.2,H₀.start.2,Y₀.image⟩
  obtain ⟨m,d,t,r,_⟩ := rayDown 𝔸 s H₀.right w (by rwa [H₀.same]) (by rwa [H₀.parent])
  rw [H₀.parent] at t m
  have C := f _ H₀.finish d r₁ k₁ r (by rwa [t])
  have p := (rayDown 𝔸 s H₀.head (asRay 𝔸 h) u e).2.2.2.2 h
  have j := (starHead 𝔸 s H₀.head (directStar 𝔸 s H₀.head H₀.star)).2
  have b : M.pred lessIndex (destOf 𝔸 P₁ i₁) (destOf 𝔸 P₁ i₂) := by
    rcases indexCompare 𝔸 (i:=destOf 𝔸 P₁ i₁) (j:=destOf 𝔸 P₁ i₂) with z|z|z
    · exact z
    · exact (earlierNe 𝔸 H₀.earlier (congrArg _ z)).elim
    have H := (starHead 𝔸 s H₀.head (directStar 𝔸 s H₀.head H₀.star)).1
    have W := atOwner 𝔸 s d
    have eq := (starStart 𝔸 (directStar 𝔸 s H₀.head H₀.star))
    rw [headSite 𝔸 H] at eq
    rw [t,←eq] at W
    exact (earlierNe 𝔸 (earlierTrans 𝔸 H₀.earlier (headEarlier 𝔸 s H W z)) rfl).elim
  obtain ⟨o,A⟩ := C.1.2.2 _ H₀.start.2 (by rwa [t]) b _ p.2
  rw [t] at A
  have Z := liveSite 𝔸 (starsLive 𝔸 s H₀.present h)
  rw [starStart 𝔸 h] at Z
  have B := liveSite 𝔸 H₀.start.1
  rw [H₀.origin] at B
  exact ⟨C.1.1,o,along_compose Y₀.upper.arc (Obj.earlier (L₀.1.compareRoots Z B m)) A Y₀.image⟩
end Hole

#print axioms Hole.through
end GapStudy.ThreeSort.Local.Obj.BLBMS
