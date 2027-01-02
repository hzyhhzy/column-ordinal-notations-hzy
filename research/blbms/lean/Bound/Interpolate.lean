import Bound.Hole
/-! An inserted value and the two related arcs, before and after restriction to its donor. -/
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


structure StarPair (E : Engine W) (g p x a q y b : Obj D) : Prop where
  upper : Shift E g p a q b p
  lower : Shift E g p x q y p
  bases : mem p q
  image : Maps g p a q b p x y
  strong : Strong (Ask g) p x q y
  below : mem y b
  hull : InHull (Ask g) q b y
  keep : ∀ i j, Maps g p x q y p i j → Maps g p a q b p i j

theorem StarPair.pull (s : StarPair E g p x a q y b) (h : Maps g p a q b p i j)
    (m : InHull (Ask g) p x i) : Maps g p x q y p i j := by
  obtain ⟨r,t⟩ := Arc.moves s.lower.arc m
  have z := (s.upper.arc.compare (s.keep _ _ t) h).1.mp rfl
  exact z ▸ t

theorem StarPair.exists_of (P : Point E g p a) (Q : Point E g q b)
    (A : Arc (Ask g) p a q b) (h : mem p q) (c : Admits x) (l : mem p x)
    (v : InHull (Ask g) p a x) : ∃ y, StarPair E g p x a q y b := by
  obtain ⟨y,m,_,_,r,w,_,s,k⟩ := new_star P Q A h c l v
  have J := shift_of_arc P Q (earlier h) A
  exact ⟨y,J,J.subshift m c l,h,m,s,r,w,k⟩

abbrev InsertAt (W : Scope D) (t : History.TrueArithmetic M) (g : Obj D)
    (p i j : M.N) (O : M.N → Obj D) (y : Obj D) :=
  StarPair (engine W t) g (baseLabel t O (parentOf (world D t) p i))
    (atLabel t O (destOf (world D t) p i)) (atLabel t O (destOf (world D t) p j))
    (baseLabel t O (ownerOf (world D t) p i)) y (atLabel t O j)

theorem Hole.interpolate (H₀ : Hole 𝔸 d₁ P₁ i₁ i₂)
    (R₀ : Room W t₀ G g z) (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (L₀ : Layer t₀ (Ask g) d₁ P₁ i₁ O) : ∃ y, InsertAt W t₀ g P₁ i₁ i₂ O y := by
  have P := L₀.1.spot R₀ e m H₀.finish
  have Q := L₀.1.spot R₀ e m H₀.later
  have X := L₀.1.base_lt H₀.start
  have A := (L₀.2.2 _ H₀.later H₀.right).1.2.1
  have V := L₀.2.1 _ H₀.finish _ H₀.start.active H₀.earlier
  rw [H₀.base] at P V
  rw [H₀.owner] at Q
  rw [H₀.origin] at X
  rw [H₀.same,H₀.parent] at A
  exact StarPair.exists_of P Q A (L₀.1.bases H₀.present H₀.head)
    (L₀.1.admissibleAt H₀.start.active) X V

#print axioms Hole.interpolate
#print axioms StarPair.pull
end GapStudy.ThreeSort.Local.Obj.BLBMS
