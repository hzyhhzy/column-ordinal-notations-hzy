import Bound.StarLink
/-! The terminal star case. Its post-trial has exactly the desired canonical word. -/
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


theorem starMap (f : fit 𝔸 d₁ (block 𝔸 P₁ (pivot 𝔸 d₁)) (stub 𝔸 P₁ i₁) (strip 𝔸 P₁ i₁))
    (w : starEnd 𝔸 P₁ i₁) (l : Ranked t₀ P₁ O)
    (v : tip 𝔸 (stub 𝔸 P₁ i₁)=ownerOf 𝔸 P₁ i₁) (n : rightCut 𝔸 d₁=i₁)
    (e : EndsAt t₀ P₁ O b)
    (J : Shift (engine W t₀) g (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O)
      (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) b (cutBase t₀ d₁ O))
    (C : CarriesHeads t₀ (Ask g) P₁ O i₁ (source 𝔸 d₁) (pivot 𝔸 d₁))
    (r : Ranked t₀ (block 𝔸 P₁ (pivot 𝔸 d₁)) O) :
    MapsAhead t₀ (Ask g) d₁ (block 𝔸 P₁ (pivot 𝔸 d₁)) O O
      (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) b := by
  refine frontMap f r J (fun _ _ _ => rfl) (by rw [v]) ?_
  intro i h d
  obtain ⟨j,u⟩ := frontPair 𝔸 f h d
  obtain ⟨g',s⟩ := stubPartner 𝔸 l.1 w j u
  have t := frontBound 𝔸 f h d
  rw [v] at g'
  rw [n] at t
  have a := C _ g' t _ s
  have B : atLabel t₀ O i₁=b := e _ (starData 𝔸 w).1
  rw [B] at a
  exact a

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem starTest (m : UpTo b z) (c : CanAppend t₀ (Ask g) .simple b) :
    WordTest t₀ G (Ask g) .starred b := by
  apply WordTest.ofLabels
  rintro p h k ⟨i,w⟩ l r
  have s := l.1.1
  obtain ⟨d,f,u,y,j,v,n,o,t⟩ := donation 𝔸 s w
  have e := label_end t₀ p b h
  have D := R₀.donorBlock m e l r w y o t
  have L := R₀.simpleWitness m c ⟨h,k,.refl _ _ _⟩ w l r
  obtain ⟨J,S,C⟩ := R₀.starLink m k l w y j
  have i' := last_live 𝔸 _ _ s (starData 𝔸 w).1
  have d' := starsLive 𝔸 s i' y
  have z' := m.trans R₀.ordinal (l.1.upto e d')
  have a := l.1.admissibleAt d'
  have M' := starMap f w l.1 v n e J C (R₀.ranked z' a D)
  obtain ⟨_,V,_⟩ := R₀.postCut z' a D f u J S m L M'
  rw [←(stubData 𝔸 s w).2.2.2]
  exact R₀.member z' a V

end Room

#print axioms Room.starTest
end GapStudy.ThreeSort.Local.Obj.BLBMS
