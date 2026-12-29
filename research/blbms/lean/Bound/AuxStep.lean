import Bound.AuxMap
/-! Transport through one ordinary copy or its final restriction. -/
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
theorem Kept.below_source (w : Kept t₀ d₁ P₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (v : live 𝔸 P₁ e₁) (l : precedes 𝔸 P₁ e₁ (startE 𝔸 (source 𝔸 d₁))) :
    live 𝔸 P₂ e₁ ∧ O e₁=O' e₁ := by
  have t := slotBefore 𝔸 (p:=P₁) (x:=pivot 𝔸 d₁)
  rw [(fitCut 𝔸 f).2] at t
  have j := (partEarlier 𝔸 f v (earlierTrans 𝔸 l t)).1
  have h := fitLive 𝔸 f j v
  have y := w _ v j
  rw [frontSame 𝔸 f v l] at h y
  exact ⟨h,y⟩

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem auxResult (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (l : Legal t₀ (Ask g) P₁ O) (w : bare 𝔸 P₁ i₁)
    (n : UpTo a z) (k : Admits a) (r : Grade t₀ (Ask g) 3 H₂ a O)
    (h : subread 𝔸 (priorTo 𝔸 P₁ i₁) H₂) (v : PivotRule 𝔸 P₁ i₁ d₁)
    (f : fit 𝔸 d₁ H₂ H₁ P₂) (p : Admits c) (d : mem c b)
    (u : AuxGrade t₀ (Ask g) P₁ i₁ O c H₁) :
    ∃ V, Grade t₀ (Ask g) 3 P₂ a V ∧ Kept t₀ d₁ H₂ O V := by
  obtain ⟨_,_,y,t⟩ := u
  obtain ⟨J,C⟩ := R₀.simpleLink m e l w v
  have L := auxMap f h (R₀.ranked n k r) v w e t J C
  exact R₀.preCut n k r f v.1 J p d (y.grade t₀) L

theorem auxStep (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (l : Legal t₀ (Ask g) P₁ O) (w : bare 𝔸 P₁ i₁)
    (p : Admits c) (d : mem c b) (r : Grade t₀ (Ask g) 3 (priorTo 𝔸 P₁ i₁) c O)
    (s : AuxCut 𝔸 P₁ i₁ H₁ P₂) (u : AuxGrade t₀ (Ask g) P₁ i₁ O c H₁) :
    AuxGrade t₀ (Ask g) P₁ i₁ O c P₂ := by
  obtain ⟨D',f,v,y⟩ := s
  obtain ⟨a,_,t⟩ := fitOk 𝔸 f
  obtain ⟨V,h,g'⟩ := R₀.auxResult m e l w (.inl (m.lower R₀.ordinal d)) p r
    (readSelf 𝔸 a) v f p d u
  refine auxGrade_mk t h ⟨?_,?_,?_⟩
  · rw [←g'.tip_eq f,(bareBefore 𝔸 l.1.1 w).2.1]
  · intro i g k
    rw [←v.2.1] at k
    exact g'.below_source f g k
  intro i j k
  obtain ⟨b',g,U,Z⟩ := y i j k
  exact ⟨_,U,Z,g'.slot b' g⟩
end Room

#print axioms Room.auxStep
end GapStudy.ThreeSort.Local.Obj.BLBMS
