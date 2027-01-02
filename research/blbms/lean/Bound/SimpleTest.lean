import Bound.AuxStep
/-! The ordinary edge and the unrestricted extension theorem for all four endings. -/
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


namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem simpleTest (m : UpTo b z) : WordTest t₀ G (Ask g) .simple b := by
  apply WordTest.ofLabels
  rintro p h k ⟨x,v⟩ l r
  have e := label_end t₀ p b h
  have P := (bareBefore 𝔸 l.1.1 v).1
  obtain ⟨c,d,n,a,w⟩ := R₀.predecessor m l e r P
  have K := R₀.ranked n a w
  apply (R₀.closed.step _).mpr
  intro y j
  rcases bareEdge 𝔸 l.1.1 v j with u|⟨s,t,d',q,i,u,f,V,rfl⟩
  · exact R₀.predecessorEdge n a w u
  have U := R₀.reach m
  have B := auxGrade_mk K.1 w (startAux l.1.1 v (label t₀ p b h))
  have A' := seriesInduct R₀.numbers t
    (auxGrade_plain R₀.numbers R₀.table U (Scope.lower U k) (R₀.reach n) p x) B
    (fun _ _ => R₀.auxStep m e l v a d w)
  have W' := R₀.prefixGrade n a w u
  have h' := n.trans R₀.ordinal (K.upto (w.ends K.1) u)
  have a' := K.admissibleAt u
  obtain ⟨_,g',_⟩ := R₀.auxResult m e l v h' a' W' (trimRead 𝔸 K.1 u) V f a d A'
  exact R₀.member h' a' g'

theorem append (m : UpTo b z) (k : Admits b) (σ : Ending) :
    CanAppend t₀ (Ask g) σ b :=
  R₀.allEndings m k (fun _ => R₀.simpleTest) (fun _ => R₀.starTest)
    (R₀.blankTest m) σ

end Room

#print axioms Room.simpleTest
#print axioms Room.append
end GapStudy.ThreeSort.Local.Obj.BLBMS
