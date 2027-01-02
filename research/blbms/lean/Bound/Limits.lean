import Bound.Room
/-! The parameter at the end bounds all live values, strictly
except at that end. -/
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


def EndsAt (t : History.TrueArithmetic M) (p : M.N) (O : M.N → Obj D) (b : Obj D) :=
  ∀ e, last (world D t) p e → O e=b

theorem label_end (t : History.TrueArithmetic M) (p : M.N) (b h : Obj D) :
    EndsAt t p (label t p b h) b := fun _ e => label_last e

namespace Ranked
variable (h₀ : Ranked t₀ P₁ O)
include h₀

theorem admissibleAt (w : live 𝔸 P₁ e₁) : Admits (O e₁) := h₀.2.1 _ w

theorem ascend (l : live 𝔸 P₁ e₁) (r : live 𝔸 P₁ e₂) (k : precedes 𝔸 P₁ e₁ e₂) :
    mem (O e₁) (O e₂) := h₀.2.2 _ l _ r k

theorem endAdmit (s : EndsAt t₀ P₁ O b) : Admits b := by
  obtain ⟨e,k⟩ := finalEvent 𝔸 h₀.1
  exact s _ k ▸ h₀.admissibleAt (last_live 𝔸 _ _ h₀.1 k)

theorem below (s : EndsAt t₀ P₁ O b) (w : live 𝔸 P₁ e₁) (u : ¬last 𝔸 P₁ e₁) :
    mem (O e₁) b := by
  obtain ⟨e,k⟩ := finalEvent 𝔸 h₀.1
  have l := (lastCases 𝔸 h₀.1 k w).resolve_left (fun v => u (v.symm ▸ k))
  exact s _ k ▸ h₀.ascend w (last_live 𝔸 _ _ h₀.1 k) l

theorem upto (s : EndsAt t₀ P₁ O b) (w : live 𝔸 P₁ e₁) : UpTo (O e₁) b := by
  by_cases u : last 𝔸 P₁ e₁
  · exact .inr (s _ u)
  exact .inl (h₀.below s w u)

theorem base_lt (m : live 𝔸 P₁ (slotE 𝔸 i₁)) :
    mem (baseLabel t₀ O (siteOf 𝔸 P₁ i₁)) (atLabel t₀ O i₁) :=
  h₀.ascend (liveSite 𝔸 m) m (slotBefore 𝔸 (p:=P₁) (x:=i₁))

theorem bases (m : live 𝔸 P₁ (slotE 𝔸 i₁)) (u : isHead 𝔸 P₁ i₁) :
    mem (baseLabel t₀ O (parentOf 𝔸 P₁ i₁)) (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) := by
  have l := goalLive 𝔸 h₀.1 m u
  have k := h₀.base_lt l
  rw [goalSite 𝔸 h₀.1 u] at k
  have r := liveSite 𝔸 m
  rw [headSite 𝔸 u] at r
  exact (h₀.admissibleAt r).ord.1 _ (h₀.ascend l r (goalBefore 𝔸 h₀.1 m u)) _ k

theorem spot (R₀ : Room W t₀ G g z) (e : EndsAt t₀ P₁ O b) (s : UpTo b z)
    (m : live 𝔸 P₁ (slotE 𝔸 i₁)) :
    Point (engine W t₀) g (baseLabel t₀ O (siteOf 𝔸 P₁ i₁)) (atLabel t₀ O i₁) :=
  R₀.spot (s.trans R₀.ordinal (h₀.upto e m)) (h₀.admissibleAt (liveSite 𝔸 m))
    (h₀.admissibleAt m) (h₀.base_lt m)
end Ranked

theorem Ranked.stored (r : Ranked t₀ P₁ (label t₀ P₁ b h))
    (l : live 𝔸 P₁ e₁) (u : ¬last 𝔸 P₁ e₁) :
    Lookup h (natObj D e₁) (label t₀ P₁ b h e₁) := by
  rcases label_cases t₀ P₁ b h e₁ with m|⟨_,w⟩
  · exact m.2
  have j := earlier (r.below (label_end _ _ _ _) l u)
  rw [w] at j
  exact (irrefl _ j).elim

theorem Legal.ends (l : Legal t₀ Δ P₁ O) (s : last 𝔸 P₁ e₁) : EndsAt t₀ P₁ O (O e₁) :=
  fun _ e => congrArg O (lastUnique 𝔸 l.1.1 e s)

#print axioms Ranked.stored
end GapStudy.ThreeSort.Local.Obj.BLBMS
