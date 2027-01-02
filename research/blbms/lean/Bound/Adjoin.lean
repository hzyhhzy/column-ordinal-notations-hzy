import Bound.Endings
/-! From one-step membership tests to closure under arbitrary substitutions. -/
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


def WordTest (t : History.TrueArithmetic M) (G : Obj D) (Δ : Oracle D) (σ : Ending)
    (b : Obj D) :=
  ∀ ⦃p O⦄, Storable t p b O → σ.onFrame (world D t) p → Legal t Δ p O →
    EarlierGrades t Δ p O → Live D G (word (world D t) p)

def CanAppend (t : History.TrueArithmetic M) (Δ : Oracle D) (σ : Ending) (b : Obj D) :=
  ∀ ⦃p O⦄, Storable t p b O → σ.onFrame (world D t) p → Legal t Δ p O →
    EarlierGrades t Δ p O → Grade t Δ 3 p b O

variable {σ₀ : Ending}

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem adjoin (m : UpTo b z) (ih : StarsBelow t₀ (Ask g) b)
    (d : WordTest t₀ G (Ask g) σ₀ b) : CanAppend t₀ (Ask g) σ₀ b := by
  intro p O s e l r
  have a := l.1.endAdmit (s.ends l.1.1)
  obtain ⟨h,w,k⟩ := s
  refine ⟨h,w,?_,k⟩
  refine R₀.invariant m a (adjoining_local R₀.numbers R₀.table (R₀.reach m) σ₀)
    ?_ ?_ w ⟨e,l.congr k,r.congr l.1.1 k.prior⟩
  · rintro i f t ⟨u,v,j⟩
    exact ⟨v,d ⟨f,t,.refl _ _ _⟩ u v j,j⟩
  rintro i f j k _ t ⟨u,v,w⟩ x
  refine ⟨?_,x.1,R₀.nextEarlier m ih (label_end _ _ _ _) v w t x⟩
  obtain ⟨_,_,a,_⟩ := x.2
  exact Ending.preserved a u

theorem closeTest (m : UpTo b z) : WordTest t₀ G (Ask g) .close b :=
  fun _ _ s e l r => R₀.closeWord m l (s.ends l.1.1) r e

theorem appendStars (m : UpTo b z) (a : Admits b)
    (simple : ∀ c, UpTo c z → WordTest t₀ G (Ask g) .simple c)
    (star : ∀ c, UpTo c z → CanAppend t₀ (Ask g) .simple c →
      WordTest t₀ G (Ask g) .starred c) :
    ∀ c, UpTo c b → AppendStar t₀ (Ask g) c := by
  refine strong_level a (R₀.reach m) (appendStar_plain R₀.numbers R₀.table) ?_
  intro c t ih _ p h k u l r
  have v := m.trans R₀.ordinal t
  exact R₀.adjoin v ih (star _ v (R₀.adjoin v ih (simple _ v))) ⟨h,k,.refl _ _ _⟩ u l r

theorem allEndings (m : UpTo b z) (a : Admits b)
    (simple : ∀ c, UpTo c z → WordTest t₀ G (Ask g) .simple c)
    (star : ∀ c, UpTo c z → CanAppend t₀ (Ask g) .simple c →
      WordTest t₀ G (Ask g) .starred c)
    (blank : WordTest t₀ G (Ask g) .blank b) :
    ∀ σ, CanAppend t₀ (Ask g) σ b := by
  have ih : StarsBelow t₀ (Ask g) b := fun c t => R₀.appendStars m a simple star c (.inl t)
  have h := R₀.adjoin m ih (simple _ m)
  rintro (_|_|_|_)
  · exact R₀.adjoin m ih blank
  · exact R₀.adjoin m ih (R₀.closeTest m)
  · exact h
  exact R₀.adjoin m ih (star _ m h)

end Room

#print axioms Room.allEndings
end GapStudy.ThreeSort.Local.Obj.BLBMS
