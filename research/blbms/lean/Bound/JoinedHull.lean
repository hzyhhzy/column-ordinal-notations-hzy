import Bound.JoinedOrder
/-! Hull membership across the cut, including the common end of a post. -/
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


theorem supportSlot {A : World} {d p s q i : A.N}
    (f : fit A d p s q) (u : FixedSlot A d q A.raw.zero i)
    (m : ¬live A s (slotE A i)) :
    ∃ v, oldTail A d p (slotE A v) ∧ live A p (slotE A v) ∧ send A d v = i := by
  obtain ⟨e,r,l,w⟩ := (supportCases f u.active).resolve_left m
  rcases splitEvent A l with h|h
  · rw [h,pushStart A] at w; exact (noStart A w).elim
  refine ⟨vertex A e,h ▸ r,h ▸ l,?_⟩
  rw [h,pushSlot A] at w
  exact slotInject A w

omit [OrderedBasis D] in
theorem Kept.base (w : Kept t₀ d₁ P₁ O O') (l : live 𝔸 P₁ (startE 𝔸 i₁))
    (s : stays 𝔸 d₁ P₁ i₁) : baseLabel t₀ O i₁ = baseLabel t₀ O' (send 𝔸 d₁ i₁) := by
  have k := w _ l (by rw [startVertex 𝔸]; exact s)
  rwa [pushStart 𝔸] at k

omit [OrderedBasis D] in
theorem Kept.slot (w : Kept t₀ d₁ P₁ O O') (l : live 𝔸 P₁ (slotE 𝔸 i₁))
    (s : stays 𝔸 d₁ P₁ i₁) : atLabel t₀ O i₁ = atLabel t₀ O' (send 𝔸 d₁ i₁) := by
  have k := w _ l (by rw [slotVertex 𝔸]; exact s)
  rwa [pushSlot 𝔸] at k

namespace Joined
variable (J₀ : Joined t₀ (Ask g) d₁ P₁ H₁ P₂ O O')
include J₀

theorem feedHull (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (v : live 𝔸 H₁ e₁) (r : oldTail 𝔸 d₁ P₁ (slotE 𝔸 i₁)) (l : live 𝔸 P₁ (slotE 𝔸 i₁))
    (n : ¬live 𝔸 H₁ (push 𝔸 d₁ (slotE 𝔸 i₁))) :
    InHull (Ask g) (baseLabel t₀ O (siteOf 𝔸 P₁ i₁)) (atLabel t₀ O i₁) (O' e₁) := by
  have h := J₀.original.1
  obtain ⟨q,c⟩ := fitCut 𝔸 J₀.weld
  rcases J₀.feedBound v with ⟨p,t⟩|u
  · rw [t]
    exact J₀.original.2.1 _ l _ q (feedEndBefore J₀.weld p r l n)
  rw [← c] at u
  rcases partOrder 𝔸 J₀.weld l r with k|k
  · obtain rfl := slotInject 𝔸 k; exact u
  have P := h.spot R₀ e m l
  rcases beforeBridge 𝔸 k with a|a
  · rw [← a] at P ⊢
    exact (h.spot R₀ e m q).hull_up u (h.ascend q l k) P
  exact P.hull_lit (Obj.trans u.low (Obj.earlier (h.ascend q (liveSite 𝔸 l) a)))

theorem corners (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b) :
    Corners t₀ (Ask g) d₁ P₂ D.B.zero O' := by
  intro j s k v a
  have f := J₀.weld
  by_cases n : live 𝔸 H₁ (slotE 𝔸 j)
  · have p := partBefore 𝔸 f n v.1 a
    rw [readSite 𝔸 (fitRead 𝔸 f) n]
    exact J₀.supply.2.1 _ n _ p ((readOrder 𝔸 (fitRead 𝔸 f) p n).mp a)
  obtain ⟨i,r,l,rfl⟩ := supportSlot f s n
  have t := fitTail 𝔸 f r
  obtain ⟨q,b'⟩ := rowMatches 𝔸 f t l
  rw [slotRow 𝔸] at q
  rw [pushSlot 𝔸,slotRow 𝔸,slotRow 𝔸] at b'
  rw [b',←J₀.kept.base (liveSite 𝔸 l) q,
    ←J₀.kept.slot l (by simpa only [slotVertex] using t)]
  rw [←pushSlot 𝔸] at n a
  rcases supportCases f v with h|⟨w,u,d,rfl⟩
  · exact J₀.feedHull R₀ m e h r l n
  rw [← J₀.early d u]
  exact J₀.original.2.1 _ l _ d ((fitOrder 𝔸 f (fitTail 𝔸 f u) t d l).mp a)

end Joined

#print axioms Joined.corners
end GapStudy.ThreeSort.Local.Obj.BLBMS
