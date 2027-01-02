import Bound.Rigid
import Bound.Paint
/-! Any two legal labellings with the same retained data agree at every exposed event. -/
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


theorem forced_step (s : fit 𝔸 d₁ P₂ H₁ P₁)
    (l : Legal t₀ Δ P₁ O) (r : Legal t₀ Δ P₁ O') (m : AgreeOn t₀ d₁ P₁ D.B.zero O O')
    (u : ∀ j, M.pred lessIndex j i₁ → RigidAt t₀ P₁ O O' j) : RigidAt t₀ P₁ O O' i₁ := by
  intro e h t
  by_cases v : chosen 𝔸 d₁ P₁ D.B.zero i₁
  · exact m e ⟨h,by rwa [t]⟩
  rcases splitEvent 𝔸 h with a|a <;> rw [t] at a
  · rw [a] at h
    exact (v (chooseBase 𝔸 s h)).elim
  rw [a] at h ⊢
  have n : ¬chosen 𝔸 d₁ P₁ i₁ i₁ := by
    rintro (w|w|w)
    · exact v (.inl w)
    · exact v (.inr (.inl w))
    exact indexSelf 𝔸 w
  obtain ⟨j,H⟩ := Hole.exists_of s h n
  refine H.forced s l r ?_
  rintro i ⟨w,d|d|d⟩
  · exact m _ ⟨w,.inl d⟩
  · exact m _ ⟨w,.inr (.inl d)⟩
  exact u _ d i w rfl

theorem legal_rigid (s : fit 𝔸 d₁ P₂ H₁ P₁) (d : Numerical W)
    (v : W.has a) (w : W.has b)
    (u : Storable t₀ P₁ a O) (t : Storable t₀ P₁ b O')
    (l : Legal t₀ Δ P₁ O) (r : Legal t₀ Δ P₁ O') (m : AgreeOn t₀ d₁ P₁ D.B.zero O O') :
    Agrees t₀ P₁ O O' := by
  obtain ⟨h,k,o⟩ := u
  obtain ⟨f,j,p⟩ := t
  have z : AgreeOn t₀ d₁ P₁ D.B.zero (label t₀ P₁ a h) (label t₀ P₁ b f) :=
    fun i h => (o i h.1).symm.trans ((m i h).trans (p i h.1))
  have J := internal_strong (B₀:=RigidAt t₀ P₁ (label t₀ P₁ a h) (label t₀ P₁ b f))
    d (rigid_plain d v (Scope.lower v k) w (Scope.lower w j))
    (fun _ => forced_step s (l.congr o) (r.congr p) z)
  exact o.trans (Agrees.trans (fun i h => J _ i h rfl) p.symm)

#print axioms legal_rigid
end GapStudy.ThreeSort.Local.Obj.BLBMS
