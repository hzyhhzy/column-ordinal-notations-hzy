import Bound.TransferMarks
/-! Order of prescribed labels after splicing. -/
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


theorem supportCases {A : World} {d p s q e : A.N}
    (f : fit A d p s q) (u : Active A d q A.raw.zero e) :
    live A s e ∨ ∃ v, oldTail A d p v ∧ live A p v ∧ push A d v = e :=
  (partTail A f u.1 u.2).imp_right fun k => fitReverse A f k u.1

theorem feedEndBefore {A : World} {d p s q e : A.N}
    (f : fit A d p s q) (u : post A d) (r : oldTail A d p e)
    (l : live A p e) (n : ¬live A s (push A d e)) :
    precedes A p (slotE A (pivot A d)) e :=
  (partOrder A f l r).resolve_left fun m => n (m.symm ▸
    last_live A _ _ (fitOk A f).2.1 (post_end f u))

namespace Joined
variable (J₀ : Joined t₀ Δ d₁ P₁ H₁ P₂ O O')
include J₀

theorem feedBelow (v : live 𝔸 H₁ e₁) (r : oldTail 𝔸 d₁ P₁ e₂) (l : live 𝔸 P₁ e₂)
    (n : ¬live 𝔸 H₁ (push 𝔸 d₁ e₂)) : mem (O' e₁) (O e₂) := by
  have h := J₀.original.1
  have q := (fitCut 𝔸 J₀.weld).1
  rcases J₀.feedBound v with ⟨b,t⟩|m
  · rw [t]; exact h.ascend q l (feedEndBefore J₀.weld b r l n)
  have u := (ord_before (J₀.supply.1.admissibleAt v).ord (h.admissibleAt q).ord).mp m.low
  rcases partOrder 𝔸 J₀.weld l r with rfl|k
  · exact u
  exact (h.admissibleAt l).ord.1 _ (h.ascend q l k) _ u

theorem increasing : Increasing t₀ d₁ P₂ D.B.zero O' := by
  have h := J₀.weld
  have u := (fitOk 𝔸 h).2.2
  refine ⟨u,fun _ v => chooseBase 𝔸 h v,
    fun _ v => ⟨last_live 𝔸 _ _ u v,chooseEnd 𝔸 h v⟩,?_,?_⟩
  · intro e l
    rcases supportCases h l with v|⟨k,r,d,rfl⟩
    · exact J₀.supply.1.admissibleAt v
    rw [← J₀.early d r]
    exact J₀.original.1.admissibleAt d
  intro e l j m k
  by_cases n : live 𝔸 H₁ j
  · have i := partBefore 𝔸 h n l.1 k
    exact J₀.supply.1.ascend i n ((readOrder 𝔸 (fitRead 𝔸 h) i n).mp k)
  obtain ⟨i,r,v,rfl⟩ := (supportCases h m).resolve_left n
  rw [← J₀.early v r]
  rcases supportCases h l with d|⟨w,s,a,rfl⟩
  · exact J₀.feedBelow d r v n
  rw [← J₀.early a s]
  exact J₀.original.1.ascend a v
    ((fitOrder 𝔸 h (fitTail 𝔸 h s) (fitTail 𝔸 h r) a v).mp k)

end Joined

#print axioms Joined.increasing
end GapStudy.ThreeSort.Local.Obj.BLBMS
