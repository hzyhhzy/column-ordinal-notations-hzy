import Bound.Through
/-! Keep a common term while increasing either or both endpoints in their original columns. -/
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


theorem run_raise (P : Point E g p a) (Q : Point E g p b) (m : UpTo a b)
    (v : Run (Ask g) a p i x) : Run (Ask g) b p i x := by
  rcases m with l|rfl
  · exact P.earlier_run v l Q
  exact v

theorem sends_raise (P : Point E g p a) (Q : Point E g p b)
    (R : Point E g q c) (S : Point E g q t)
    (l : UpTo a b) (m : UpTo c t) (v : Sends (Ask g) p a q c x y) :
    Sends (Ask g) p b q t x y := by
  obtain ⟨i,u,h,k⟩ := v
  exact ⟨i,u,run_raise P Q l h,run_raise R S m k⟩

namespace Hole
variable (H₀ : Hole (world D t₀) d₁ P₁ i₁ i₂) (L₀ : Layer t₀ (Ask g) d₁ P₁ i₁ O)
    (Y₀ : InsertAt W t₀ g P₁ i₁ i₂ O y)
include H₀ L₀ Y₀

theorem rightPartner (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (f : ∀ i, Reachable t₀ (Ask g) d₁ P₁ i₁ O i)
    (v : FixedSlot 𝔸 d₁ P₁ i₁ k₁) (h : isHead 𝔸 P₁ k₁)
    (u : headsAt 𝔸 P₁ (ownerOf 𝔸 P₁ k₁) i₁) (t : M.pred lessIndex i₁ k₁)
    (j : stars 𝔸 P₁ i₁ (parentOf 𝔸 P₁ k₁) j₁) :
    chosen 𝔸 d₁ P₁ i₁ j₁ ∧ Sends (Ask g)
      (baseLabel t₀ O (parentOf 𝔸 P₁ k₁)) (atLabel t₀ O (destOf 𝔸 P₁ k₁))
      (baseLabel t₀ O (ownerOf 𝔸 P₁ k₁)) (atLabel t₀ O k₁) (atLabel t₀ O j₁) y := by
  have s := H₀.valid
  have N := (friendData 𝔸 s h u).2
  have r := H₀.first k₁ v.2 (by rw [N]; exact atOwner 𝔸 s h) t
  obtain ⟨i,w,B⟩ := partnerRight 𝔸 s h (by rw [←N]; exact H₀.row) r
  obtain ⟨o,d,L⟩ := H₀.through L₀ Y₀ f w (by rw [N]; exact parentLess 𝔸 s h) j
  have I : FixedSlot 𝔸 d₁ P₁ i₁ i := ⟨rayLive 𝔸 s H₀.later.1 w,o⟩
  have D : FixedSlot 𝔸 d₁ P₁ i₁ (destOf 𝔸 P₁ k₁) := ⟨goalLive 𝔸 s v.1 h,(L₀.2.2 _ v h).1.1⟩
  have P := L₀.1.spot R₀ e m I
  have Q := L₀.1.spot R₀ e m D
  have S := L₀.1.spot R₀ e m v
  rw [raySite 𝔸 w] at P
  rw [goalSite 𝔸 s h] at Q
  rw [headSite 𝔸 h,←N] at S
  rw [←N]
  refine ⟨d,sends_raise P Q Y₀.upper.right S ?_ ?_ L⟩
  · exact B.elim (fun a => .inr (congrArg _ a)) (fun a => .inl (L₀.1.ascend I.active D.active a))
  have U := H₀.nearest v.active (headEarlier 𝔸 s h u t)
  exact U.elim (fun a => .inr (congrArg O a))
    (fun a => .inl (L₀.1.ascend H₀.later.active v.active a))
end Hole

#print axioms Hole.rightPartner
end GapStudy.ThreeSort.Local.Obj.BLBMS
