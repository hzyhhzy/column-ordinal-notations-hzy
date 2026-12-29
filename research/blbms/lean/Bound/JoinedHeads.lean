import Bound.JoinedHull
import Bound.KeepLaws
/-! Head and partner equations on the prescribed part of a splice. -/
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


theorem feedChosen {A : World} {d p s q i : A.N} (f : fit A d p s q)
    (l : live A s (slotE A i)) : chosen A d q A.raw.zero i := by
  simpa only [slotVertex] using partFeed A f l

theorem keptChosen {A : World} {d p s q i : A.N} (f : fit A d p s q)
    (l : live A p (slotE A i)) (m : stays A d p i) :
    chosen A d q A.raw.zero (send A d i) := by
  simpa only [pushSlot,slotVertex] using partPush A f l (by rw [slotVertex A]; exact m)

namespace Joined
variable (J₀ : Joined t₀ Δ d₁ P₁ H₁ P₂ O O')
include J₀

theorem feedTied (l : live 𝔸 H₁ (slotE 𝔸 i₁)) (h : isHead 𝔸 P₂ i₁) :
    Tied t₀ Δ d₁ P₂ D.B.zero O' i₁ := by
  have f := J₀.weld
  have s := fitRead 𝔸 f
  have e := readBackHead 𝔸 s l h
  obtain ⟨a,b,c,t⟩ := readPointer 𝔸 s e
  have v := J₀.supply.2.2 i₁ l e
  have k := J₀.supply.1.1
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [c]; exact feedChosen f (goalLive 𝔸 k l e)
  · rw [a,b,c]; exact v.1.1
  · intro j _ w y i u
    rw [b] at u
    obtain ⟨m,n⟩ := readBackPartner 𝔸 s l w y u
    rw [a,b,c]
    exact ⟨feedChosen f (starsLive 𝔸 k (friendLive 𝔸 k l e m) n),v.1.2 j m y i n⟩
  · rw [a,b,c,t]; exact v.2.1
  intro w
  rw [a]
  rcases partEnter 𝔸 f l h w with u|⟨p,rfl,x⟩
  · exact v.2.2 u
  have r := (partPost 𝔸 f p).1
  have j := (J₀.original.2.2 _ (fitCut 𝔸 f).1 r).2.2 x
  rw [←headSite 𝔸 r,(fitCut 𝔸 f).2,J₀.pivotLabel,J₀.atPost p] at j
  rw [←headSite 𝔸 e,post_site f p]
  exact j

theorem suffixTied (u : takes 𝔸 d₁ P₁ i₁) (l : live 𝔸 P₁ (slotE 𝔸 i₁))
    (h : isHead 𝔸 P₁ i₁) (c : ¬(post 𝔸 d₁ ∧ i₁=leftCut 𝔸 d₁)) :
    Tied t₀ Δ d₁ P₂ D.B.zero O' (send 𝔸 d₁ i₁) := by
  have f := J₀.weld
  obtain ⟨a,a',b,b',t,t',x,y⟩ := tailHead 𝔸 f u h c
  have r := J₀.original.1.1
  have g := goalLive 𝔸 r l h
  have m := liveSite 𝔸 g
  rw [goalSite 𝔸 r h] at m
  have n := liveSite 𝔸 l
  rw [headSite 𝔸 h] at n
  have A := (J₀.kept.base n a).trans (congrArg _ a'.symm)
  have B := (J₀.kept.base m b).trans (congrArg _ b')
  have C := (J₀.kept.slot g t).trans (congrArg _ t')
  have H := J₀.kept.slot l (takeStays 𝔸 u)
  have v := J₀.original.2.2 i₁ l h
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [←t']; exact keptChosen f g t
  · rw [←A,←B,←C,←H]; exact v.1.1
  · intro j z w k i o
    obtain ⟨p,q,p₀,d,b₀,rfl,s,q₀,rfl⟩ := tailPartner 𝔸 f u h c w k z o
    have e := friendLive 𝔸 r l h d
    have l' := starsLive 𝔸 r e s
    refine ⟨keptChosen f l' q₀,?_⟩
    rw [←A,←B,←C,←H,←J₀.kept.slot e p₀,←J₀.kept.slot l' q₀]
    exact v.1.2 _ d b₀ _ s
  · rw [←A,←B,←C,←H,←x]; exact v.2.1
  rw [←A,←H,y]; exact v.2.2

theorem tied (l : FixedSlot 𝔸 d₁ P₂ D.B.zero i₁) (h : isHead 𝔸 P₂ i₁) :
    Tied t₀ Δ d₁ P₂ D.B.zero O' i₁ := by
  by_cases n : live 𝔸 H₁ (slotE 𝔸 i₁)
  · exact J₀.feedTied n h
  have v := (partTail 𝔸 J₀.weld l.1 l.active.2).resolve_left n
  obtain ⟨i,t,rfl,k,r,m⟩ := tailFrom 𝔸 J₀.weld v l.1 h n
  exact J₀.suffixTied t k r m

end Joined

theorem Joined.layer (J₀ : Joined t₀ (Ask g) d₁ P₁ H₁ P₂ O O')
    (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b) :
    Layer t₀ (Ask g) d₁ P₂ D.B.zero O' :=
  ⟨J₀.increasing,J₀.corners R₀ m e,fun _ => J₀.tied⟩

#print axioms Joined.layer
end GapStudy.ThreeSort.Local.Obj.BLBMS
