import Bound.LayerOrder
/-! The direct partner condition extends along every nonempty ray. Strong arcs compose on all-star rays. -/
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


theorem Layer.follow (v : Layer t₀ Δ d₁ P₁ n₁ O)
    (ih : ∀ k, M.pred lessIndex k i₁ → Reachable t₀ Δ d₁ P₁ n₁ O k) :
    Reachable t₀ Δ d₁ P₁ n₁ O i₁ := by
  intro l h r j w u
  have s := v.1.1
  have a := v.2.2 _ l h
  by_cases e : r = parentOf 𝔸 P₁ i₁
  · subst r
    obtain ⟨rfl,k⟩ := rayParent 𝔸 s h w
    exact ⟨a.1,fun m => a.2.1 (k m)⟩
  obtain ⟨m,d,t,f,q⟩ := rayDown 𝔸 s h w u e
  have L : FixedSlot 𝔸 d₁ P₁ n₁ (destOf 𝔸 P₁ i₁) :=
    ⟨goalLive 𝔸 s l.1 h,a.1.1⟩
  have H := ih _ (indexTrans 𝔸 (goalLess 𝔸 s h) (ownerLess 𝔸 s h)) L d r j f
    (by rwa [t])
  have Y := liveSite 𝔸 (rayLive 𝔸 s l.1 w)
  rw [raySite 𝔸 w] at Y
  have Z := liveSite 𝔸 L.1
  rw [goalSite 𝔸 s h] at Z
  have B := earlier (v.1.compareRoots Y Z m)
  unfold Routed Partners at H
  rw [t] at H
  refine ⟨⟨H.1.1,Arc.trans H.1.2.1 B a.1.2.1,?_⟩,?_⟩
  · intro k c g n y z
    obtain ⟨i,k',p,b,r⟩ := throughDonor 𝔸 s h w u e g n z
    obtain ⟨j',V⟩ := a.1.2.2 k c g n _ k'
    obtain ⟨j'',U⟩ := H.1.2.2 i j' p b _ r
    exact ⟨j'',along_compose a.1.2.1 B U V⟩
  intro z
  exact Strong.trans (H.2 (q z).2) H.1.2.1 B (a.2.1 (q z).1)

theorem Layer.reach (v : Layer t₀ (Ask g) d₁ P₁ n₁ (label t₀ P₁ b h))
    (d : Numerical W) (s : W.has g) (m : W.has b) (u : W.has h) :
    ∀ i, Reachable t₀ (Ask g) d₁ P₁ n₁ (label t₀ P₁ b h) i :=
  internal_strong d (reachable_plain d s m u _ _ _) (fun _ => v.follow)

#print axioms Layer.reach
end GapStudy.ThreeSort.Local.Obj.BLBMS
