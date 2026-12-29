import Bound.StarHyp
/-! Qualifications of all strict prefixes survive an arbitrary trial. -/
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


namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem nextEarlier (m : UpTo b z) (ih : StarsBelow t₀ (Ask g) b)
    (e : EndsAt t₀ P₁ O b) (u : Legal t₀ (Ask g) P₁ O) (h : EarlierGrades t₀ (Ask g) P₁ O)
    (k : before j b) (t : Substitute t₀ (Ask g) P₁ P₂ O (label t₀ P₂ b j)) :
    EarlierGrades t₀ (Ask g) P₂ (label t₀ P₂ b j) := by
  obtain ⟨L,d,s,f,l,a⟩ := t
  have v : Storable t₀ P₂ b (label t₀ P₂ b j) := ⟨j,k,.refl _ _ _⟩
  have J : Joined t₀ (Ask g) d P₁ s P₂ O (label t₀ P₂ b j) :=
    ⟨f,u,L.restrict (fitRead 𝔸 f),l,a⟩
  refine R₀.inductPrefix m k L.1 ?_
  intro i r n H
  by_cases x : chosen 𝔸 d P₂ D.B.zero (vertex 𝔸 i)
  · exact J.activeGrade R₀ m e h L v ⟨r,x⟩ n
  have t := trimRead 𝔸 L.1.1 r
  have G' := L.restrict t
  have y := L.1.below (label_end _ _ _ _) r n
  have w := v.restrict t G'.1 (G'.ends (endTrim 𝔸 L.1.1 r)) R₀.numbers (R₀.reach m)
    (Scope.down (R₀.reach m) y)
  exact (ih _ y).apply w (gapStar f r x) G' H
end Room

#print axioms Room.nextEarlier
end GapStudy.ThreeSort.Local.Obj.BLBMS
