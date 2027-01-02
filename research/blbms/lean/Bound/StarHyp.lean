import Bound.GradeByLabel
/-! The induction hypothesis for all strictly smaller terminal stars. -/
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


def EndsStar (A : World) (p : A.N) := ∃ i, starEnd A p i

def AppendStar (t : History.TrueArithmetic M) (Δ : Oracle D) (b : Obj D) :=
  Admits b → ∀ p, ∀ h, before h b → EndsStar (world D t) p →
    Legal t Δ p (label t p b h) → EarlierGrades t Δ p (label t p b h) →
    Grade t Δ 3 p b (label t p b h)

def StarsBelow (t : History.TrueArithmetic M) (Δ : Oracle D) (b : Obj D) :=
  ∀ c, mem c b → AppendStar t Δ c

theorem appendStar_test (d : Numerical W) (s : Platform W τ δ) (a : Refers W τ u) :
    Testable W τ (fun x => AppendStar t₀ (δ x) (u x)) := by
  unfold AppendStar EndsStar
  repeat' first | apply legal_test d | apply earlierGrades_test d | apply grade_test d | val_step

theorem appendStar_plain (d : Numerical W) (s : W.has g) :
    Plain W (OneArg D) (AppendStar t₀ (Ask g)) :=
  plain2 (F:=fun g b => AppendStar t₀ (Ask g) b)
    (fun l a => appendStar_test d (.full l) a) (.const s) (Mark.id W)

theorem AppendStar.apply (t : AppendStar t₀ Δ b) (w : Storable t₀ P₁ b O)
    (p : EndsStar 𝔸 P₁) (l : Legal t₀ Δ P₁ O) (r : EarlierGrades t₀ Δ P₁ O) :
    Grade t₀ Δ 3 P₁ b O := by
  have a := l.1.endAdmit (w.ends l.1.1)
  obtain ⟨h,u,k⟩ := w
  exact (t a _ _ u p (l.congr k) (r.congr l.1.1 k.prior)).congr k.symm

theorem gapStar {A : World} {d p s q e : A.N} (f : fit A d p s q)
    (l : live A q e) (u : ¬chosen A d q A.raw.zero (vertex A e)) :
    EndsStar A (trim A q e) := by
  have t := (fitOk A f).2.2
  rcases splitEvent A l with h|h
  · exact (u (chooseBase A f (h ▸ l))).elim
  have m : live A q (slotE A (vertex A e)) := h ▸ l
  obtain ⟨j,w,_⟩ := omitted A f m u
  have r := trimRead A t l
  have v : last A (trim A q e) (slotE A (vertex A e)) := by
    rw [←h]; exact endTrim A t l
  have z := readBackHead A r (last_live A _ _ (readOk A r).2 v) j
  exact ⟨_,(starEndData A).mpr ⟨v,z,(readPointer A r z).2.2.2.mp w⟩⟩

#print axioms appendStar_plain
#print axioms gapStar
end GapStudy.ThreeSort.Local.Obj.BLBMS
