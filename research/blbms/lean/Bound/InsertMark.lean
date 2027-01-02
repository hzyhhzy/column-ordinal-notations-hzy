import Bound.NextLayer
/-! One simultaneous preservation proof for order, hulls, old and new arcs, strength and entry data. -/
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


namespace Hole
variable (H₀ : Hole (world D t₀) d₁ P₁ i₁ i₂) (L₀ : Layer t₀ (Ask g) d₁ P₁ i₁ O)
    (Y₀ : InsertAt W t₀ g P₁ i₁ i₂ O (atLabel t₀ O i₁))
include H₀ L₀ Y₀

theorem growing (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b) :
    Increasing t₀ d₁ P₁ ((𝔸).raw.S i₁) O := by
  have r := L₀.1
  refine ⟨r.1,fun _ h => chosen_next (r.2.1 _ h),fun _ l => (r.atEnd l).next,?_,?_⟩
  · intro i l
    rcases r.pull l with u|⟨rfl,_⟩
    · exact r.admissibleAt u
    exact Y₀.lower.right.top
  intro i l j t q
  rcases r.pull l with u|⟨rfl,_⟩ <;> rcases r.pull t with v|⟨rfl,_⟩
  · exact r.ascend u v q
  · exact (ord_before (r.admissibleAt u).ord Y₀.lower.right.top.ord).mp
      (H₀.leftHull L₀ Y₀ R₀ m e u q).low
  · exact H₀.rightBound L₀ Y₀ v q
  exact (earlierNe 𝔸 q rfl).elim

theorem enlarged (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b) :
    Corners t₀ (Ask g) d₁ P₁ ((𝔸).raw.S i₁) O := by
  intro i l j t q
  rcases l.pull with u|⟨rfl,_⟩ <;> rcases L₀.1.pull t with v|⟨rfl,_⟩
  · exact L₀.2.1 _ u _ v q
  · exact H₀.rightHull L₀ Y₀ R₀ m e u q
  · rw [headSite 𝔸 H₀.head]
    exact H₀.leftHull L₀ Y₀ R₀ m e v q
  exact (earlierNe 𝔸 q rfl).elim

theorem tied : Tied t₀ (Ask g) d₁ P₁ ((𝔸).raw.S i₁) O i₁ := by
  refine ⟨⟨chosen_next H₀.start.2,Y₀.lower.arc,?_⟩,fun _ => Y₀.strong,
    fun h => (H₀.closed h).elim⟩
  intro k _ h l i s
  exact (H₀.pull L₀ Y₀ h l s).imp_left chosen_next

theorem insert (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (f : ∀ i, Reachable t₀ (Ask g) d₁ P₁ i₁ O i) :
    Layer t₀ (Ask g) d₁ P₁ ((𝔸).raw.S i₁) O :=
  L₀.advance (H₀.growing L₀ Y₀ R₀ m e) (H₀.enlarged L₀ Y₀ R₀ m e)
    (fun _ => H₀.tied L₀ Y₀)
    (fun _ _ v h u t _ j => H₀.rightPartner L₀ Y₀ R₀ m e f v h u t j)
end Hole

#print axioms Hole.insert
end GapStudy.ThreeSort.Local.Obj.BLBMS
