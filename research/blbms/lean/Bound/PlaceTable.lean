import Bound.Placed
/-! Storing the simultaneous assignment strictly below its implicit top. -/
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


theorem placed_test (d : Numerical W) (n : NRead W τ ξ)
    (p : NRead W τ η) (s : NRead W τ ζ) (q : NRead W τ ξ₁)
    (l : Refers W τ u) (h : Refers W τ v) (m : Refers W τ w) (k : Refers W τ u₁)
    (i : NRead W τ ξ₂) (j : Refers W τ u₂) :
    Testable W τ (fun x => ¬last 𝔸 (ξ₁ x) (ξ₂ x) ∧
      Placed t₀ (ξ x) (η x) (ζ x) (label t₀ (η x) (u x) (v x))
        (label t₀ (ζ x) (w x) (u₁ x)) (ξ₂ x) (u₂ x)) := by
  unfold Placed
  repeat' val_step

theorem placed_local (d : Numerical W) (l : W.has b) (v : W.has h)
    (u : W.has c) (r : W.has k) (d₁ P₁ H₁ P₂ : M.N) :
    LocalTable W (fun i y => ¬last 𝔸 P₂ i ∧
      Placed t₀ d₁ P₁ H₁ (label t₀ P₁ b h) (label t₀ H₁ c k) i y) := by
  intro X τ i j m n
  exact plain6 (F:=fun b h c k i j => ¬last 𝔸 P₂ (getNat i) ∧
    Placed t₀ d₁ P₁ H₁ (label t₀ P₁ b h) (label t₀ H₁ c k) (getNat i) j)
    (fun a h c k i j => placed_test d (.const d d₁) (.const d P₁)
      (.const d H₁) (.const d P₂) a h c k (.number d i) j) (.const l) (.const v)
      (.const u) (.const r) m n

theorem savePlaced (d : Numerical W) (a : Admits b) (u : W.has b) (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (e : EndsAt t₀ P₂ O₁ b) (r : Increasing t₀ d₁ P₂ D.B.zero O₁)
    (w : ∀ i y, Placed t₀ d₁ P₁ H₁ O O' i y → y=O₁ i)
    (p : LocalTable W (fun i y => ¬last 𝔸 P₂ i ∧ Placed t₀ d₁ P₁ H₁ O O' i y)) :
    ∃ k, before k b ∧ AgreeOn t₀ d₁ P₂ D.B.zero O₁ (label t₀ P₂ b k) := by
  let S := fun i y => ¬last 𝔸 P₂ i ∧ Placed t₀ d₁ P₁ H₁ O O' i y
  have m : PartialFn S := fun _ _ _ l t => (w _ _ l.2).trans (w _ _ t.2).symm
  obtain ⟨n,j⟩ := key_bound 𝔸 r.1
  obtain ⟨k,l,g⟩ := make_table d u a p m
    (fun i y t => (w _ _ t.2).symm ▸ Obj.earlier (r.below e (placedActive f t.2) t.1))
    ⟨n,fun i y t => j i (placedActive f t.2).1⟩
  refine ⟨k,l,?_⟩
  intro i h
  by_cases z : last 𝔸 P₂ i
  · rw [e _ z,label_last z]
  obtain ⟨y,v⟩ := placedTotal f h O O'
  rw [← w _ _ v]
  exact (Stored.read ⟨z,g.lookup m ⟨z,v⟩⟩).symm

#print axioms savePlaced
#print axioms placed_local
end GapStudy.ThreeSort.Local.Obj.BLBMS
