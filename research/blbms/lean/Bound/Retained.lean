import Bound.Prefixes
import Bound.FeedLaw
/-! Transfer grades below the last event in the two prescribed regions of a trial. -/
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


omit [OrderedBasis D] in
theorem Kept.restrict (v : Kept t₀ d₁ P₁ O O') (s : subread 𝔸 P₁ P₂) :
    Kept t₀ d₁ P₂ O O' := fun _ l j => v _ (readLive 𝔸 s l) (readStays 𝔸 s l j)

namespace Joined
variable (J₀ : Joined t₀ (Ask g) d₁ P₁ H₁ P₂ O O')
include J₀

theorem supplyFull (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b) :
    ∃ c, UpTo c z ∧ Admits c ∧ Grade t₀ (Ask g) 3 H₁ c O' := by
  have q := (fitCut 𝔸 J₀.weld).1
  have v := m.trans R₀.ordinal (J₀.original.1.upto e q)
  have u := J₀.original.1.admissibleAt q
  rcases J₀.avail with ⟨p,r⟩|⟨_,c,t,r,_⟩
  · exact ⟨_,v,u,R₀.bareHigh v u (fitPost 𝔸 J₀.weld p).1 r⟩
  exact ⟨c,.inl (v.lower R₀.ordinal t),
    J₀.supply.1.endAdmit (r.ends J₀.supply.1.1),r⟩

theorem tailGrade (R₀ : Room W t₀ G g z) (m : UpTo b z)
    (h : EarlierGrades t₀ (Ask g) P₁ O) (L : Legal t₀ (Ask g) P₂ O')
    (v : Storable t₀ P₂ b O') (t : oldTail 𝔸 d₁ P₁ e₁) (l : live 𝔸 P₁ e₁)
    (n : ¬last 𝔸 P₂ (push 𝔸 d₁ e₁)) :
    Grade t₀ (Ask g) 3 (trim 𝔸 P₂ (push 𝔸 d₁ e₁)) (O' (push 𝔸 d₁ e₁)) O' := by
  have f := J₀.weld
  have s := trimRead 𝔸 J₀.original.1.1 l
  have d := fitLive 𝔸 f (fitTail 𝔸 f t) l
  have q := trimRead 𝔸 L.1.1 d
  have y := L.restrict q
  have a := y.ends (endTrim 𝔸 L.1.1 d)
  have r := h _ l (fun u => n (fitLast 𝔸 f u).2)
  have w := J₀.early l t
  have c := m.trans R₀.ordinal (L.1.upto (v.ends L.1.1) d)
  rw [w] at r
  exact R₀.step c (L.1.admissibleAt d) r
    ⟨y,_,_,fitChunk 𝔸 f t l,J₀.kept.restrict s,J₀.avail⟩
    (v.restrict q y.1 a R₀.numbers (R₀.reach m) (R₀.reach c))

theorem activeGrade (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (h : EarlierGrades t₀ (Ask g) P₁ O) (L : Legal t₀ (Ask g) P₂ O')
    (v : Storable t₀ P₂ b O') (l : Active 𝔸 d₁ P₂ D.B.zero e₁) (n : ¬last 𝔸 P₂ e₁) :
    Grade t₀ (Ask g) 3 (trim 𝔸 P₂ e₁) (O' e₁) O' := by
  have f := J₀.weld
  rcases supportCases f l with w|⟨_,t,u,rfl⟩
  · obtain ⟨c,x,a,s⟩ := J₀.supplyFull R₀ m e
    have r := J₀.supply.1.1
    by_cases k : last 𝔸 H₁ e₁
    · by_cases p : post 𝔸 d₁
      · have i := lastUnique 𝔸 r k (post_end f p)
        rw [i] at n ⊢
        exact J₀.tailGrade R₀ m h L v (fitPivot 𝔸 f) (fitCut 𝔸 f).1 n
      rw [trimFeed 𝔸 f p k,s.end_eq r k]; exact s
    rw [← (readPrior (fitRead 𝔸 f) w k).2]
    exact R₀.prefixGrade x a s w
  exact J₀.tailGrade R₀ m h L v t u n
end Joined

#print axioms Joined.activeGrade
end GapStudy.ThreeSort.Local.Obj.BLBMS
