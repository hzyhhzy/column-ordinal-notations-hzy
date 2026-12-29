import Bound.LeftSide
/-! Bounds and triangle requirements for all retained positions after the fresh mark. -/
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

omit L₀ H₀ in
theorem insertAdmit : Admits y := Y₀.lower.right.top

theorem rightBound (v : Active 𝔸 d₁ P₁ i₁ e₁) (t : precedes 𝔸 P₁ (slotE 𝔸 i₁) e₁) :
    mem y (O e₁) := by
  rcases H₀.nearest v t with rfl|n
  · exact Y₀.below
  exact (L₀.1.admissibleAt v).ord.1 _ (L₀.1.ascend H₀.later.active v n) _ Y₀.below

theorem rightHull (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (v : FixedSlot 𝔸 d₁ P₁ i₁ k₁) (t : precedes 𝔸 P₁ (slotE 𝔸 i₁) (slotE 𝔸 k₁)) :
    InHull (Ask g) (baseLabel t₀ O (siteOf 𝔸 P₁ k₁)) (atLabel t₀ O k₁) y := by
  rcases H₀.nearest v.active t with h|n
  · obtain rfl := slotInject 𝔸 h
    rw [H₀.owner]; exact Y₀.hull
  have P := L₀.1.spot R₀ e m v
  rcases beforeBridge 𝔸 n with l|s
  · rw [←l,H₀.owner] at P ⊢
    exact Y₀.upper.right.hull_up Y₀.hull (L₀.1.ascend H₀.later.active v.active n) P
  exact P.hull_lit (Obj.earlier ((L₀.1.admissibleAt (L₀.1.site v.1)).ord.1 _
    (L₀.1.ascend H₀.later.active (L₀.1.site v.1) s) _ Y₀.below))

theorem beforeTop (e : EndsAt t₀ P₁ O b) : mem y b := by
  obtain ⟨j,t⟩ := finalEvent 𝔸 H₀.valid
  have h := toLast H₀.valid H₀.present
    (fun u => beforeLast H₀.valid H₀.present H₀.later.1 H₀.left u) t
  exact e _ t ▸ H₀.rightBound L₀ Y₀ (L₀.1.atEnd t) h

end Hole

#print axioms Hole.rightHull
#print axioms Hole.beforeTop
end GapStudy.ThreeSort.Local.Obj.BLBMS
