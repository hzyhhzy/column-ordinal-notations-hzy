import Bound.NextEarlier
/-! Four kinds of terminal event and the common coinduction invariant. -/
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


inductive Ending
  | blank | close | simple | starred

def Ending.onFrame (σ : Ending) (A : World) (p : A.N) : Prop :=
  match σ with
  | .blank => emptyEnd A p
  | .close => shut A p
  | .simple => ∃ i, bare A p i
  | .starred => EndsStar A p

variable {σ₀ : Ending}

theorem Ending.preserved {A : World} {d p s q : A.N} (f : fit A d p s q)
    (l : σ₀.onFrame A p) : σ₀.onFrame A q := by
  cases σ₀ with
  | blank =>
    refine (emptyData A (p:=q)).mpr ?_
    have t := (fitLast A f ((emptyData A (p:=p)).mp l)).2
    rw [pushStart A,←(tipMatches A f).2.1] at t
    exact t
  | close => exact (tipMatches A f).2.2.mp l
  | simple =>
    obtain ⟨i,v⟩ := l
    exact ⟨_,fitBare A f v⟩
  | starred =>
    obtain ⟨i,v⟩ := l
    obtain ⟨m,h,k⟩ := starData A v
    obtain ⟨j,t⟩ := tipHead A f m h
    have w := (fitLast A f m).2
    rw [pushSlot A] at w
    exact ⟨_,(starEndData A).mpr ⟨w,j,t.mp k⟩⟩

def Adjoining (t : History.TrueArithmetic M) (Δ : Oracle D) (σ : Ending) (b : Obj D)
    (p : M.N) (h : Obj D) :=
  σ.onFrame (world D t) p ∧ Legal t Δ p (label t p b h) ∧ EarlierGrades t Δ p (label t p b h)

theorem ending_test (d : Numerical W) (p : NRead W τ ξ) (σ : Ending) :
    Testable W τ (fun x => σ.onFrame 𝔸 (ξ x)) := by
  cases σ <;> simp only [Ending.onFrame,EndsStar] <;> repeat' graph_step

theorem adjoining_test (d : Numerical W) (s : Platform W τ δ) (a : Refers W τ u)
    (p : NRead W τ ξ) (k : Refers W τ v) (σ : Ending) :
    Testable W τ (fun x => Adjoining t₀ (δ x) σ (u x) (ξ x) (v x)) :=
  (ending_test d p σ).and ((legal_test d s p a k).and (earlierGrades_test d s p a k))

theorem adjoining_local (d : Numerical W) (s : W.has g) (v : W.has b) (σ : Ending) :
    LocalTable W (Adjoining t₀ (Ask g) σ b) := by
  intro X τ u w l k
  exact plain4 (F:=fun g b p h => Adjoining t₀ (Ask g) σ b (getNat p) h)
    (fun g b p h => adjoining_test d (.full g) b (.number d p) h σ)
    (.const s) (.const v) l k

#print axioms Ending.preserved
#print axioms adjoining_local
end GapStudy.ThreeSort.Local.Obj.BLBMS
