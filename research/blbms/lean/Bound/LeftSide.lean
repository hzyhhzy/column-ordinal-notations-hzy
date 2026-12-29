import Bound.Interpolate
/-! The existing left partners remain partners of the inserted head. This also puts every earlier active label in its hull. -/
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

theorem pull (m : headsAt 𝔸 P₁ (ownerOf 𝔸 P₁ i₁) k₁) (l : M.pred lessIndex k₁ i₁)
    (s : stars 𝔸 P₁ k₁ (parentOf 𝔸 P₁ i₁) j₁) :
    chosen 𝔸 d₁ P₁ i₁ j₁ ∧
    Sends (Ask g) (baseLabel t₀ O (parentOf 𝔸 P₁ i₁)) (atLabel t₀ O (destOf 𝔸 P₁ i₁))
      (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) y (atLabel t₀ O j₁) (atLabel t₀ O k₁) := by
  have A := (L₀.2.2 i₂ H₀.later H₀.right).1.2.2
  unfold Partners at A
  rw [H₀.same,H₀.parent] at A
  obtain ⟨v,u⟩ := A k₁ (.inr (.inr l)) m (indexTrans 𝔸 l H₀.lt) j₁ s
  have k := friendLive 𝔸 H₀.valid H₀.present H₀.head m
  have j : FixedSlot 𝔸 d₁ P₁ i₁ j₁ := ⟨starsLive 𝔸 H₀.valid k s,v⟩
  have t := L₀.2.1 _ H₀.start _ j.active (partnerBefore 𝔸 H₀.valid H₀.head m l s)
  rw [H₀.origin] at t
  exact ⟨v,StarPair.pull Y₀ u t⟩

theorem leftHead (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (v : headsAt 𝔸 P₁ (ownerOf 𝔸 P₁ i₁) k₁) (l : M.pred lessIndex k₁ i₁) :
    InHull (Ask g) (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) y (atLabel t₀ O k₁) := by
  obtain ⟨j,r,u,t,f,h⟩ := priorStar 𝔸 H₀.valid H₀.head H₀.free v l
  have C := (H₀.pull L₀ Y₀ u t h).2
  have X := (Along.right C (Obj.earlier Y₀.bases))
  rcases f with rfl|n
  · exact X
  have J := fun {i} (e : headsAt 𝔸 P₁ (ownerOf 𝔸 P₁ i₁) i) => friendLive 𝔸 H₀.valid H₀.present H₀.head e
  have w : FixedSlot 𝔸 d₁ P₁ i₁ j := ⟨J u,.inr (.inr t)⟩
  have k : FixedSlot 𝔸 d₁ P₁ i₁ k₁ := ⟨J v,.inr (.inr l)⟩
  have a := friendData 𝔸 H₀.valid H₀.head u
  have b := headEarlier 𝔸 H₀.valid a.1 (by rw [a.2]; exact v) n
  have P := L₀.1.spot R₀ e m w
  have T := L₀.2.1 _ w _ k.active b
  rw [headSite 𝔸 a.1,a.2] at P T
  exact P.hull_up T ((ord_before P.top.ord Y₀.lower.right.top.ord).mp X.low) Y₀.lower.right

theorem leftHull (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (v : Active 𝔸 d₁ P₁ i₁ e₁) (t : precedes 𝔸 P₁ e₁ (slotE 𝔸 i₁)) :
    InHull (Ask g) (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) y (O e₁) := by
  rcases beforeHead 𝔸 H₀.valid H₀.head v.1 t with l|rfl|⟨i,rfl,d,w⟩
  · exact Y₀.lower.right.hull_lit (Obj.earlier (L₀.1.ascend v (L₀.1.owner H₀.present H₀.head) l))
  · exact Y₀.lower.right.hull_arg
  exact H₀.leftHead L₀ Y₀ R₀ m e d w

end Hole

#print axioms Hole.leftHull
end GapStudy.ThreeSort.Local.Obj.BLBMS
