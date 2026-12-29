import Bound.LabelTests
import Bound.Language
/-! The legal label conditions on the active events. A valuation is
a function for reasoning about the conditions. Only internally
represented valuations will be used in the recursive predicates. -/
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

noncomputable abbrev baseLabel (t : History.TrueArithmetic M) (O : M.N → Obj D) (i : M.N) :=
  O (startE (world D t) i)
noncomputable abbrev atLabel (t : History.TrueArithmetic M) (O : M.N → Obj D) (i : M.N) :=
  O (slotE (world D t) i)

def Ranked (t : History.TrueArithmetic M) (p : M.N) (O : M.N → Obj D) :=
  ok (world D t) p ∧
  (∀ e, live (world D t) p e → Admits (O e)) ∧
  ∀ e, live (world D t) p e → ∀ u, live (world D t) p u →
    precedes (world D t) p e u → mem (O e) (O u)

def Triangle (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N) (O : M.N → Obj D) :=
  ∀ i, live (world D t) p (slotE (world D t) i) →
    ∀ e, live (world D t) p e → precedes (world D t) p e (slotE (world D t) i) →
      InHull Δ (baseLabel t O (siteOf (world D t) p i)) (atLabel t O i) (O e)

def Sends (Δ : Oracle D) (p a q b x y : Obj D) := Along Δ p a Δ q b p x y

def CarriesHeads (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N)
    (O : M.N → Obj D) (i r j : M.N) :=
  ∀ k, headsAt (world D t) p (ownerOf (world D t) p i) k →
    M.pred lessIndex k i → ∀ u, stars (world D t) p k r u →
      Sends Δ (baseLabel t O r) (atLabel t O j)
        (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i)
        (atLabel t O u) (atLabel t O k)

def Connected (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N)
    (O : M.N → Obj D) (i r j : M.N) :=
  Arc Δ (baseLabel t O r) (atLabel t O j)
    (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i) ∧
  CarriesHeads t Δ p O i r j

def AtVertex (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N)
    (O : M.N → Obj D) (i : M.N) :=
  Connected t Δ p O i (parentOf (world D t) p i) (destOf (world D t) p i) ∧
  (markedAt (world D t) p i →
    Strong Δ (baseLabel t O (parentOf (world D t) p i))
      (atLabel t O (destOf (world D t) p i))
      (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i)) ∧
  (inside (world D t) p i →
    EntryPoint Δ (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i))

def Legal (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N) (O : M.N → Obj D) :=
  Ranked t p O ∧ Triangle t Δ p O ∧
  ∀ i, live (world D t) p (slotE (world D t) i) → isHead (world D t) p i →
    AtVertex t Δ p O i

def Agrees (t : History.TrueArithmetic M) (p : M.N) (O O' : M.N → Obj D) :=
  ∀ e, live (world D t) p e → O e = O' e

macro "ord_step" : tactic => `(tactic| first | label_step | language_step | graph_step)

theorem rank_test (d : Numerical W) (l : NRead W τ ξ) (a : Refers W τ u)
    (h : Refers W τ v) :
    Testable W τ (fun x => Ranked t₀ (ξ x) (label t₀ (ξ x) (u x) (v x))) := by
  unfold Ranked
  repeat' ord_step

theorem triangle_test (d : Numerical W) (s : Platform W τ δ)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Triangle t₀ (δ x) (ξ x) (label t₀ (ξ x) (u x) (v x))) := by
  unfold Triangle baseLabel atLabel
  repeat' ord_step

theorem atVertex_test (d : Numerical W) (s : Platform W τ δ)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v) (i : NRead W τ η) :
    Testable W τ (fun x => AtVertex t₀ (δ x) (ξ x) (label t₀ (ξ x) (u x) (v x)) (η x)) := by
  unfold AtVertex Connected CarriesHeads Sends baseLabel atLabel
  repeat' ord_step

theorem legal_test (d : Numerical W) (s : Platform W τ δ)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Legal t₀ (δ x) (ξ x) (label t₀ (ξ x) (u x) (v x))) := by
  unfold Legal
  repeat' first | apply rank_test d | apply triangle_test d | apply atVertex_test d | graph_step

theorem agrees_test (d : Numerical W) (c : NRead W τ ζ)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v)
    (m : NRead W τ η) (b : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun x => Agrees t₀ (ζ x)
      (label t₀ (ξ x) (u x) (v x)) (label t₀ (η x) (w x) (u₁ x))) := by
  unfold Agrees
  repeat' ord_step

#print axioms legal_test
end GapStudy.ThreeSort.Local.Obj.BLBMS
