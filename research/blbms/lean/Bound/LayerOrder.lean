import Bound.LayerTests
import Bound.IndexOrder
/-! Order properties, upper bounds and column bases of a partially marked frame. -/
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


namespace Increasing
variable (L₀ : Increasing t₀ d₁ P₁ n₁ O)
include L₀

theorem root (m : live 𝔸 P₁ (startE 𝔸 i₁)) : Active 𝔸 d₁ P₁ n₁ (startE 𝔸 i₁) :=
  ⟨m,by rw [startVertex 𝔸]; exact L₀.2.1 _ m⟩

theorem site (m : live 𝔸 P₁ (slotE 𝔸 i₁)) :
    Active 𝔸 d₁ P₁ n₁ (startE 𝔸 (siteOf 𝔸 P₁ i₁)) := L₀.root (liveSite 𝔸 m)

theorem owner (m : live 𝔸 P₁ (slotE 𝔸 i₁)) (h : isHead 𝔸 P₁ i₁) :
    Active 𝔸 d₁ P₁ n₁ (startE 𝔸 (ownerOf 𝔸 P₁ i₁)) := by
  rw [←headSite 𝔸 h]
  exact L₀.site m

theorem atEnd (e : last 𝔸 P₁ e₁) : Active 𝔸 d₁ P₁ n₁ e₁ := L₀.2.2.1 _ e
theorem admissibleAt (m : Active 𝔸 d₁ P₁ n₁ e₁) : Admits (O e₁) := L₀.2.2.2.1 _ m

theorem ascend (m : Active 𝔸 d₁ P₁ n₁ e₁) (v : Active 𝔸 d₁ P₁ n₁ e₂)
    (t : precedes 𝔸 P₁ e₁ e₂) : mem (O e₁) (O e₂) := L₀.2.2.2.2 _ m _ v t

theorem below (e : EndsAt t₀ P₁ O b) (m : Active 𝔸 d₁ P₁ n₁ e₁)
    (n : ¬last 𝔸 P₁ e₁) : mem (O e₁) b := by
  obtain ⟨i,l⟩ := finalEvent 𝔸 L₀.1
  exact e _ l ▸ L₀.ascend m (L₀.atEnd l) (toLast L₀.1 m.1 n l)

theorem upto (e : EndsAt t₀ P₁ O b) (m : Active 𝔸 d₁ P₁ n₁ e₁) : UpTo (O e₁) b := by
  by_cases l : last 𝔸 P₁ e₁
  · exact .inr (e _ l)
  exact .inl (L₀.below e m l)

theorem base_lt (m : FixedSlot 𝔸 d₁ P₁ n₁ i₁) :
    mem (baseLabel t₀ O (siteOf 𝔸 P₁ i₁)) (atLabel t₀ O i₁) :=
  L₀.ascend (L₀.site m.1) m.active (slotBefore 𝔸 (p:=P₁) (x:=i₁))

theorem spot (R₀ : Room W t₀ G g z) (e : EndsAt t₀ P₁ O b) (s : UpTo b z)
    (m : FixedSlot 𝔸 d₁ P₁ n₁ i₁) :
    Point (engine W t₀) g (baseLabel t₀ O (siteOf 𝔸 P₁ i₁)) (atLabel t₀ O i₁) :=
  R₀.spot (s.trans R₀.ordinal (L₀.upto e m.active)) (L₀.admissibleAt (L₀.site m.1))
    (L₀.admissibleAt m.active) (L₀.base_lt m)

theorem compareRoots (l : live 𝔸 P₁ (startE 𝔸 i₁)) (r : live 𝔸 P₁ (startE 𝔸 i₂))
    (m : M.pred lessIndex i₁ i₂) : mem (baseLabel t₀ O i₁) (baseLabel t₀ O i₂) :=
  L₀.ascend (L₀.root l) (L₀.root r) (earlierRows 𝔸 m)

theorem bases (m : live 𝔸 P₁ (slotE 𝔸 i₁)) (u : isHead 𝔸 P₁ i₁) :
    mem (baseLabel t₀ O (parentOf 𝔸 P₁ i₁)) (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) := by
  have h := liveSite 𝔸 (goalLive 𝔸 L₀.1 m u)
  rw [goalSite 𝔸 L₀.1 u] at h
  exact L₀.compareRoots h (L₀.owner m u).1 (parentLess 𝔸 L₀.1 u)

end Increasing

#print axioms Increasing.spot
#print axioms Increasing.bases
end GapStudy.ThreeSort.Local.Obj.BLBMS
