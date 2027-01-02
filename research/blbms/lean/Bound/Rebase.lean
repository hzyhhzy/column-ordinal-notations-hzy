import Bound.ChangeTrial
/-! Bounded invariant comparing two possible last values of the same labelled frame. -/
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

variable {B₁ B₂ Z₀ : Obj D → Obj D → Prop} {A₁ A₂ : M.N → Obj D → Prop}
    {B₀ : M.N → Prop}


def RunIncl (Δ : Oracle D) (p a b : Obj D) :=
  ∀ i, before i p → ∀ x, before x a → Run Δ a p i x → Run Δ b p i x

theorem runIncl_test (d : Numerical W) (s : Platform W τ δ)
    (p : Refers W τ u) (a : Refers W τ v) (b : Refers W τ w) :
    Testable W τ (fun x => RunIncl (δ x) (u x) (v x) (w x)) := by
  unfold RunIncl
  repeat' calc_step

theorem equalRuns_test (d : Numerical W) (s : Platform W τ δ)
    (p : Refers W τ u) (a : Refers W τ v) (b : Refers W τ w) :
    Testable W τ (fun x => SameValues (δ x) (u x) (v x) (δ x) (w x)) := by
  refine ((runIncl_test d s p a b).and (runIncl_test d s p b a)).congr ?_
  exact fun _ => ⟨fun f i l x => ⟨fun k => f.1 i l x k.low k,fun k => f.2 i l x k.low k⟩,
    fun h => ⟨fun i l x _ => (h i l x).mp,fun i l x _ => (h i l x).mpr⟩⟩

def ChoiceTip (A : World) (n : ℕ) (p i : A.N) :=
  if n=1 then bare A p i else HeadEnd A p i

theorem ChoiceTip.head {A : World} {p i : A.N} (u : ChoiceTip A n p i) :
    HeadEnd A p i := by
  unfold ChoiceTip at u
  split at u
  · exact bareData A u
  exact u

theorem ChoiceTip.image {A : World} {p q s d i : A.N}
    (u : ChoiceTip A n p i) (k : fit A d p s q) : ChoiceTip A n q (send A d i) := by
  unfold ChoiceTip at *
  by_cases w : n=1 <;> simp only [w, if_pos, if_false] at u ⊢
  · exact fitBare A k u
  exact u.image k

theorem choice_test (d : Numerical W) (l : NRead W τ ξ) (k : NRead W τ η) :
    Testable W τ (fun x => ChoiceTip 𝔸 n (ξ x) (η x)) := by
  by_cases u : n=1
  · simp only [ChoiceTip,if_pos u]
    repeat' graph_step
  simp only [ChoiceTip,if_neg u,HeadEnd]
  repeat' graph_step

def Rebase (t : History.TrueArithmetic M) (Δ : Oracle D) (n : ℕ)
    (a b : Obj D) (p : M.N) (h : Obj D) :=
  (∃ i, ChoiceTip (world D t) n p i) ∧
  Grade t Δ 3 p a (label t p a h) ∧
  SameValues Δ (baseLabel t (label t p a h) (tip (world D t) p)) a Δ b

theorem rebase_test (d : Numerical W) (s : Platform W τ δ)
    (a : Refers W τ u) (b : Refers W τ v) (l : NRead W τ ξ) (h : Refers W τ w) :
    Testable W τ (fun x => Rebase t₀ (δ x) n (u x) (v x) (ξ x) (w x)) := by
  unfold Rebase baseLabel
  repeat' first | apply choice_test d | apply grade_test d | label_step | apply equalRuns_test d | graph_step

theorem rebase_local (d : Numerical W) (f : W.has g) (u : W.has a) (v : W.has b) (n : ℕ) :
    LocalTable W (Rebase t₀ (Ask g) n a b) := by
  intro X τ i j m k
  exact plain5 (F:=fun g a b i h => Rebase t₀ (Ask g) n a b (getNat i) h)
    (fun s a b l r => rebase_test d (.full s) a b (.number d l) r)
    (Mark.const f) (Mark.const u) (Mark.const v) m k

#print axioms rebase_local
end GapStudy.ThreeSort.Local.Obj.BLBMS
