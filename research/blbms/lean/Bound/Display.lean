import Bound.Storage
import Bound.BareEnds
/-! A class of boards represented by a local condition on the frame and table. -/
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


theorem plain_someN (d : Numerical W)
    (p : Plain W (extra τ) (fun x => P₀ x.1 (getNat x.2))) :
    Plain W τ (fun x => ∃ i, P₀ x i) := by
  have e : (fun x => ∃ i, P₀ x i) = (fun x => ∃ y : Obj D, Here y ∧ P₀ x (getNat y)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨i,h⟩; exact ⟨_,nat_mem D i,by simpa using h⟩
    rintro ⟨_,_,h⟩; exact ⟨_,h⟩
  rw [e]
  exact Plain.some (R:=fun x i => P₀ x (getNat i)) false (Mark.const d.omega) p

def Display (b : Obj D) (I : M.N → Obj D → Prop) (x : Obj D) :=
  before x b ∧ ∃ p, ∃ h, before h x ∧ x=board p h ∧ I p h

theorem LocalTable.display (p : LocalTable W A₁) (d : Numerical W) (w : W.has b) :
    Plain W (OneArg D) (Display b A₁) := by
  refine (Plain.before (Mark.id W) (Mark.const w)).and ?_
  refine plain_someN (P₀:=fun x i => ∃ h, before h x ∧ x=board i h ∧ A₁ i h) d ?_
  refine Plain.some (τ:=extra (OneArg D)) (R:=fun x h =>
    x.1 = board (getNat x.2) h ∧ A₁ (getNat x.2) h) true (Mark.id W).fst ?_
  have i := (Mark.snd W (OneArg D)).fst
  have j := Mark.snd W (extra (OneArg D))
  exact (plain3 (F:=fun x i h => x=board (getNat i) h)
    (fun a k f => board_test d a (.number d k) f)
    (Mark.id W).fst.fst i j).and (p i j)

theorem display_iff :
    Display b A₁ (board P₁ h) ↔ before (board P₁ h) b ∧ A₁ P₁ h := by
  constructor
  · rintro ⟨m,_,_,_,e,k⟩
    obtain ⟨rfl,rfl⟩ := board_eq.mp e
    exact ⟨m,k⟩
  exact fun ⟨m,k⟩ => ⟨m,_,_,tail_low _ _,rfl,k⟩

#print axioms LocalTable.display
end GapStudy.ThreeSort.Local.Obj.BLBMS
