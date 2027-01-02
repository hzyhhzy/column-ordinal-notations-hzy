import Bound.PostQuery
import Bound.StubLaws
/-! Removing the final star and its attachment gives the bare witness. -/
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


theorem Legal.stub (l : Legal t₀ Δ P₁ O) (w : starEnd 𝔸 P₁ i₁) :
    Legal t₀ Δ (_root_.BLBMS.Numeric.stub 𝔸 P₁ i₁) O := by
  have s := l.1.1
  have v := fun {i} => stubLive 𝔸 (e:=i) s w
  have r := fun {i k} => stubOrder 𝔸 (e:=i) (u:=k) s w
  refine ⟨⟨(stubData 𝔸 s w).1,fun _ k => l.1.admissibleAt (v k),
    fun _ k _ j t => l.1.ascend (v k) (v j) (r k j t)⟩,?_,?_⟩
  · intro i k e j t
    rw [←stubSite 𝔸 s w k]
    exact l.2.1 _ (v k) _ (v j) (r j k t)
  intro i k h
  obtain ⟨u,a,b,c,x,y⟩ := stubPointer 𝔸 s w h
  have d := l.2.2 _ (v k) u
  unfold AtVertex Connected CarriesHeads at d
  rw [a,b,c] at d
  refine ⟨⟨d.1.1,?_⟩,fun m => d.2.1 (x m),fun m => d.2.2 (y m)⟩
  intro j g t p e
  obtain ⟨f,h'⟩ := stubPartner 𝔸 s w g e
  exact d.1.2 _ f t _ h'

theorem previousEq {A : World} {p q i e : A.N}
    (h : previous A p q e) (l : live A q i) : trim A q i=trim A p i := by
  by_cases n : last A q i
  · rw [trimLast A (readOk A (previousRead A h).1).2 n,priorTrim A h n]
  exact (readPrior (previousRead A h).1 l n).2

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem earlierOfPrevious (m : UpTo b z) (a : Admits b)
    (w : Grade t₀ (Ask g) 3 P₂ b O) (u : previous 𝔸 P₁ P₂ e₁) :
    EarlierGrades t₀ (Ask g) P₁ O := by
  intro i k n
  obtain ⟨j,l⟩ := previousRead 𝔸 u
  have d := (previousLive 𝔸 u).mpr ⟨k,toLast (readOk 𝔸 j).1 k n l⟩
  rw [←previousEq u d]
  exact R₀.prefixGrade m a w d

theorem simpleWitness (m : UpTo b z) (c : CanAppend t₀ (Ask g) .simple b)
    (s : Storable t₀ P₁ b O) (w : starEnd 𝔸 P₁ i₁)
    (l : Legal t₀ (Ask g) P₁ O) (r : EarlierGrades t₀ (Ask g) P₁ O) :
    Grade t₀ (Ask g) 1 (stub 𝔸 P₁ i₁) b O := by
  obtain ⟨v,g,y⟩ := starData 𝔸 w
  have e := s.ends l.1.1
  obtain ⟨u,f,j,_⟩ := stubData 𝔸 l.1.1 w
  obtain ⟨_,_,x,a,k⟩ := R₀.predecessor m l e r (priorHead 𝔸 l.1.1 v g)
  have n := l.stub w
  have t : EndsAt t₀ (stub 𝔸 P₁ i₁) O b := (e _ v) ▸ n.ends (bareData 𝔸 f).1
  obtain ⟨h,o,q⟩ := s
  have p : Agrees t₀ (stub 𝔸 P₁ i₁) O (label t₀ P₁ b h) :=
    fun _ d => q _ (stubLive 𝔸 l.1.1 w d)
  have z' := R₀.reach m
  have S := ((n.1.congr p).save (fun _ i => (p _ (last_live 𝔸 _ _ u i)).symm.trans (t _ i))
    R₀.numbers z' (label_local R₀.numbers z' (Scope.lower z' o) P₁)).congr p.symm
  exact R₀.bareLow m (l.1.endAdmit e) f (c S ⟨_,f⟩ n (R₀.earlierOfPrevious x a k j))
end Room

#print axioms Room.simpleWitness
end GapStudy.ThreeSort.Local.Obj.BLBMS
