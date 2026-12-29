import Bound.Route
/-! The two donors of an omitted star and its right witness are available at the insertion stage. -/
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


structure Hole (A : World) (d p i w : A.N) : Prop where
  valid : ok A p
  present : live A p (slotE A i)
  fresh : ¬chosen A d p i i
  head : isHead A p i
  star : markedAt A p i
  free : gap A p i
  closed : ¬inside A p i
  known : chosen A d p i w
  row : headsAt A p (ownerOf A p i) w
  lt : A.pred lessIndex i w
  parent : parentOf A p w = parentOf A p i
  first : ∀ k, chosen A d p i k → headsAt A p (ownerOf A p i) k →
    A.pred lessIndex i k → ¬A.pred lessIndex k w

namespace Hole
variable {A₀ : World} {d p₀ i w₀ j₀ k₀ : A₀.N}

theorem exists_of (f : fit A₀ d j₀ k₀ p₀) (u : live A₀ p₀ (slotE A₀ i))
    (n : ¬chosen A₀ d p₀ i i) : ∃ w, Hole A₀ d p₀ i w := by
  obtain ⟨h,s,k,e,w,c,r,t,v,z⟩ := omitted A₀ f u n
  exact ⟨w,(fitOk A₀ f).2.2,u,n,h,s,k,e,c,r,t,v,z⟩

variable (D₀ : Hole A₀ d p₀ i w₀)
include D₀

theorem later : FixedSlot A₀ d p₀ i w₀ :=
  ⟨friendLive A₀ D₀.valid D₀.present D₀.head D₀.row,D₀.known⟩

theorem right : isHead A₀ p₀ w₀ := (friendData A₀ D₀.valid D₀.head D₀.row).1

theorem same : ownerOf A₀ p₀ w₀ = ownerOf A₀ p₀ i :=
  (friendData A₀ D₀.valid D₀.head D₀.row).2

theorem start : FixedSlot A₀ d p₀ i (destOf A₀ p₀ i) :=
  ⟨goalLive A₀ D₀.valid D₀.present D₀.head,
    .inr (.inr (indexTrans A₀ (goalLess A₀ D₀.valid D₀.head) (ownerLess A₀ D₀.valid D₀.head)))⟩

theorem finish : FixedSlot A₀ d p₀ i (destOf A₀ p₀ w₀) := by
  have q := goalLess A₀ D₀.valid D₀.right
  rw [D₀.same] at q
  exact ⟨goalLive A₀ D₀.valid D₀.later.1 D₀.right,
    .inr (.inr (indexTrans A₀ q (ownerLess A₀ D₀.valid D₀.head)))⟩

theorem origin : siteOf A₀ p₀ (destOf A₀ p₀ i) = parentOf A₀ p₀ i :=
  goalSite A₀ D₀.valid D₀.head

theorem base : siteOf A₀ p₀ (destOf A₀ p₀ w₀) = parentOf A₀ p₀ i :=
  (goalSite A₀ D₀.valid D₀.right).trans D₀.parent

theorem owner : siteOf A₀ p₀ w₀ = ownerOf A₀ p₀ i :=
  (headSite A₀ D₀.right).trans D₀.same

theorem earlier : precedes A₀ p₀ (slotE A₀ (destOf A₀ p₀ i)) (slotE A₀ (destOf A₀ p₀ w₀)) := by
  have s := directStar A₀ D₀.valid D₀.head D₀.star
  rw [←D₀.parent] at s
  have l := atOwner A₀ D₀.valid D₀.head
  rw [←D₀.same] at l
  exact partnerBefore A₀ D₀.valid D₀.right l D₀.lt s

theorem left : precedes A₀ p₀ (slotE A₀ i) (slotE A₀ w₀) :=
  headEarlier A₀ D₀.valid D₀.right (by rw [D₀.same]; exact atOwner A₀ D₀.valid D₀.head) D₀.lt

theorem nearest (m : Active A₀ d p₀ i j₀) (l : precedes A₀ p₀ (slotE A₀ i) j₀) :
    slotE A₀ w₀ = j₀ ∨ precedes A₀ p₀ (slotE A₀ w₀) j₀ :=
  anchorRight A₀ D₀.valid D₀.present D₀.head D₀.row D₀.first m.1 m.2 l

end Hole

#print axioms Hole.earlier
#print axioms Hole.nearest
end GapStudy.ThreeSort.Local.Obj.BLBMS
