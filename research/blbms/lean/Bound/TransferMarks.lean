import Bound.UniquePaint
import Bound.PartHeads
/-! The numerical interface for a trial: equality before the cut. A post fixes the shared value by its end condition. -/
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


def AgreesBefore (t : History.TrueArithmetic M) (d p : M.N) (O U : M.N → Obj D) :=
  ∀ e, live (world D t) p e → precedes (world D t) p e (slotE (world D t) (pivot (world D t) d)) →
    O e=U (push (world D t) d e)

structure Joined (t : History.TrueArithmetic M) (Δ : Oracle D) (d p s q : M.N)
    (O V : M.N → Obj D) : Prop where
  weld : fit (world D t) d p s q
  original : Legal t Δ p O
  supply : Legal t Δ s V
  kept : Kept t d p O V
  avail : Available t Δ d s O V

theorem post_end {A : World} {d p s q : A.N}
    (f : fit A d p s q) (u : post A d) :
    last A s (push A d (slotE A (pivot A d))) := by
  rw [pushSlot A,(fitPost A f u).2]
  exact (bareData A (fitPost A f u).1).1

theorem post_site {A : World} {d p s q : A.N}
    (f : fit A d p s q) (u : post A d) :
    siteOf A s (rightCut A d) = _root_.BLBMS.Numeric.target A d := by
  have h := lastRow A (fitOk A f).2.1 (bareData A (fitPost A f u).1).1
  rwa [slotRow A,(fitTip A f).1] at h

omit [OrderedBasis D] in
theorem Kept.meets (f : fit 𝔸 d₁ P₁ H₁ P₂) (v : Kept t₀ d₁ P₁ O O') :
    AgreesBefore t₀ d₁ P₁ O O' := fun _ l r => v _ l (partEarlier 𝔸 f l r).1

omit [OrderedBasis D] in
theorem AgreesBefore.congr (v : AgreesBefore t₀ d₁ P₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (u : Agrees t₀ P₁ O O₁) (w : Agrees t₀ H₁ O' O₂) : AgreesBefore t₀ d₁ P₁ O₁ O₂ :=
  fun _ l r => (u _ l).symm.trans ((v _ l r).trans (w _ (partEarlier 𝔸 f l r).2))

theorem AgreesBefore.overlap (v : AgreesBefore t₀ d₁ P₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (u : Available t₀ Δ d₁ H₁ O O') (l : live 𝔸 P₁ e₁) (r : stays 𝔸 d₁ P₁ (vertex 𝔸 e₁))
    (w : live 𝔸 H₁ (push 𝔸 d₁ e₁)) : O e₁ = O' (push 𝔸 d₁ e₁) := by
  rcases partOverlap 𝔸 f l r w with h|⟨p,rfl⟩
  · exact v _ l h
  exact ((u.resolve_right fun k => k.1 p).2.end_eq (fitOk 𝔸 f).2.1 (post_end f p)).symm

namespace Joined
variable (J₀ : Joined t₀ Δ d₁ P₁ H₁ P₂ O O')
include J₀

theorem early (v : live 𝔸 P₁ e₁) (w : oldTail 𝔸 d₁ P₁ e₁) :
    O e₁ = O' (push 𝔸 d₁ e₁) := J₀.kept _ v (fitTail 𝔸 J₀.weld w)

theorem pivotLabel :
    baseLabel t₀ O (source 𝔸 d₁)=baseLabel t₀ O' (_root_.BLBMS.Numeric.target 𝔸 d₁) := by
  have q := J₀.kept _ (sourceLive J₀.weld) (by rw [startVertex 𝔸]; exact pivotRoot 𝔸 J₀.weld)
  rwa [pushStart 𝔸,(fitTip 𝔸 J₀.weld).2] at q

theorem atPost (u : post 𝔸 d₁) :
    atLabel t₀ O (pivot 𝔸 d₁) = atLabel t₀ O' (rightCut 𝔸 d₁) := by
  have v := J₀.early (fitCut 𝔸 J₀.weld).1 (fitPivot 𝔸 J₀.weld)
  rwa [pushSlot 𝔸,(fitPost 𝔸 J₀.weld u).2] at v

theorem feedBound (l : live 𝔸 H₁ e₁) :
    (post 𝔸 d₁ ∧ O' e₁ = atLabel t₀ O (pivot 𝔸 d₁)) ∨
      InHull Δ (baseLabel t₀ O (source 𝔸 d₁)) (atLabel t₀ O (pivot 𝔸 d₁)) (O' e₁) := by
  rcases J₀.avail with ⟨j,k⟩|⟨_,_,_,_,k⟩
  · have u := (bareData 𝔸 (fitPost 𝔸 J₀.weld j).1).1
    rcases lastCases 𝔸 J₀.supply.1.1 u l with e|e
    · exact .inl ⟨j,k.end_eq J₀.supply.1.1 (e.symm ▸ u)⟩
    right
    rw [J₀.pivotLabel,J₀.atPost j,←post_site J₀.weld j]
    exact J₀.supply.2.1 _ (last_live 𝔸 _ _ J₀.supply.1.1 u) _ l e
  exact .inr (k _ l)
end Joined

#print axioms Joined.feedBound
#print axioms AgreesBefore.overlap
end GapStudy.ThreeSort.Local.Obj.BLBMS
