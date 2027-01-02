import Bound.SeedAppend
/-! A bounded formula for internal induction over the starting graphs. -/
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


def Planted (t : History.TrueArithmetic M) (Δ : Oracle D) (κ z : Obj D) (n : M.N) :=
  ∃ a, mem a κ ∧ Admits a ∧ ∃ h, before h a ∧
    Registered Δ 3 (seedFrame (world D t) n) a h ∧
    Paired t Δ κ z (seedFrame (world D t) n) (label t (seedFrame (world D t) n) a h)

theorem paired_test (d : Numerical W) (s : Platform W τ δ) (l : NRead W τ ξ)
    (a : Refers W τ u) (h : Refers W τ v) (b : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun i => Paired t₀ (δ i) (w i) (u₁ i) (ξ i) (label t₀ (ξ i) (u i) (v i))) := by
  unfold Paired Candidate baseLabel atLabel
  repeat' ord_step

theorem planted_test (d : Numerical W) (s : Platform W τ δ) (b : Refers W τ w)
    (k : Refers W τ u₁) (l : NRead W τ ξ) :
    Testable W τ (fun i => Planted t₀ (δ i) (w i) (u₁ i) (ξ i)) := by
  unfold Planted
  repeat' first | apply registered_test d | apply paired_test d | graph_step

theorem planted_plain (d : Numerical W) (s : W.has g) (v : W.has x) (w : W.has z) :
    Plain W (OneArg D) (fun j => Planted t₀ (Ask g) x z (getNat j)) :=
  plain4 (F:=fun g x z j => Planted t₀ (Ask g) x z (getNat j))
    (fun l a k j => planted_test d (.full l) a k (.number d j))
    (.const s) (.const v) (.const w) (Mark.id W)

theorem planted_mk (m : mem a x) (v : Admits a)
    (r : Grade t₀ Δ 3 (seedFrame 𝔸 n₁) a O) (p : Paired t₀ Δ x z (seedFrame 𝔸 n₁) O) :
    Planted t₀ Δ x z n₁ := by
  obtain ⟨h,l,w,e⟩ := r
  exact ⟨a,m,v,h,l,w,p.congr e⟩

#print axioms planted_plain
#print axioms planted_mk
end GapStudy.ThreeSort.Local.Obj.BLBMS
