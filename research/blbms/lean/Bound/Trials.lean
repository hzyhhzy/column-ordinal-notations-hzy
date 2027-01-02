import Bound.Grades
/-! A trial is one substitution with fixed terminal label.
The supply is read at a lower label, or at the restricted slot
of the cut label for a post-cut. -/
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

def Kept (t : History.TrueArithmetic M) (d p : M.N) (O O' : M.N → Obj D) :=
  ∀ e, live (world D t) p e → stays (world D t) d p (vertex (world D t) e) →
    O e = O' (push (world D t) d e)

def Available (t : History.TrueArithmetic M) (Δ : Oracle D) (d s : M.N)
    (O O' : M.N → Obj D) :=
  (post (world D t) d ∧
    Grade t Δ 1 s (atLabel t O (pivot (world D t) d)) O') ∨
  (¬post (world D t) d ∧ ∃ c, mem c (atLabel t O (pivot (world D t) d)) ∧
    Grade t Δ 3 s c O' ∧
    ∀ e, live (world D t) s e →
      InHull Δ (baseLabel t O (source (world D t) d))
        (atLabel t O (pivot (world D t) d)) (O' e))

def Substitute (t : History.TrueArithmetic M) (Δ : Oracle D) (p q : M.N)
    (O O' : M.N → Obj D) :=
  Legal t Δ q O' ∧ ∃ d s, fit (world D t) d p s q ∧
    Kept t d p O O' ∧ Available t Δ d s O O'

def Trial (t : History.TrueArithmetic M) (Δ : Oracle D) (b x y : Obj D) :=
  ∃ p, ∃ h, before h x ∧ x = board p h ∧
    ∃ q, ∃ k, before k y ∧ y = board q k ∧
      Substitute t Δ p q (label t p b h) (label t q b k)

theorem trial_iff :
    Trial t₀ Δ b (board P₁ h) (board P₂ k) ↔
    Substitute t₀ Δ P₁ P₂ (label t₀ P₁ b h) (label t₀ P₂ b k) := by
  constructor
  · rintro ⟨p,f,_,o,q,g,_,v,s⟩
    obtain ⟨rfl,rfl⟩ := board_eq.mp o
    obtain ⟨rfl,rfl⟩ := board_eq.mp v
    exact s
  exact fun s => ⟨_,_,tail_low _ _,rfl,_,_,tail_low _ _,rfl,s⟩


theorem kept_test (d : Numerical W) (c : NRead W τ ζ)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v)
    (m : NRead W τ η) (b : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun x => Kept t₀ (ζ x) (ξ x)
      (label t₀ (ξ x) (u x) (v x)) (label t₀ (η x) (w x) (u₁ x))) := by
  unfold Kept
  repeat' ord_step

theorem available_test (d : Numerical W) (s : Platform W τ δ)
    (c : NRead W τ ζ) (r : NRead W τ ξ₁)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v)
    (m : NRead W τ η) (b : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun x => Available t₀ (δ x) (ζ x) (ξ₁ x)
      (label t₀ (ξ x) (u x) (v x)) (label t₀ (η x) (w x) (u₁ x))) := by
  unfold Available atLabel baseLabel
  repeat' first | label_step | apply grade_test d | ord_step

theorem substitute_test (d : Numerical W) (s : Platform W τ δ)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v)
    (m : NRead W τ η) (b : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun x => Substitute t₀ (δ x) (ξ x) (η x)
      (label t₀ (ξ x) (u x) (v x)) (label t₀ (η x) (w x) (u₁ x))) := by
  unfold Substitute
  repeat' first | apply legal_test d | apply kept_test d | apply available_test d | graph_step

theorem trial_test (d : Numerical W) (s : Platform W τ δ)
    (l : Refers W τ u) (a : Refers W τ v) (h : Refers W τ w) :
    Testable W τ (fun x => Trial t₀ (δ x) (u x) (v x) (w x)) := by
  unfold Trial
  repeat' first | apply board_test d | apply substitute_test d | graph_step

def play (W : Scope D) (t : History.TrueArithmetic M) : Play W where
  good := Obligation t
  move := Trial t
  obligation := fun d s u v w => obligation_test d s u v w
  transition := fun d s u v w => trial_test d s u v w

#print axioms play
end GapStudy.ThreeSort.Local.Obj.BLBMS
