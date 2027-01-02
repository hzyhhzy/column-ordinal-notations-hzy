import Bound.Coinduction
/-! At a bare unstarred tip, the lower and upper tests have the same local requirements. -/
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


def BareWith (t : History.TrueArithmetic M) (Δ : Oracle D) (n : ℕ)
    (b : Obj D) (p : M.N) (h : Obj D) :=
  (∃ i, bare (world D t) p i) ∧ Grade t Δ n p b (label t p b h)

theorem bareWith_test (d : Numerical W) (s : Platform W τ δ)
    (a : Refers W τ u) (l : NRead W τ ξ) (h : Refers W τ v) :
    Testable W τ (fun x => BareWith t₀ (δ x) n (u x) (ξ x) (v x)) := by
  unfold BareWith
  repeat' first | apply grade_test d | graph_step

theorem bareWith_local (d : Numerical W) (w : W.has g) (h : W.has b) (n : ℕ) :
    LocalTable W (BareWith t₀ (Ask g) n b) := by
  intro X τ u v m k
  exact plain4 (F:=fun g b i h => BareWith t₀ (Ask g) n b (getNat i) h)
    (fun f a l r => bareWith_test d (.full f) a (.number d l) r)
    (Mark.const w) (Mark.const h) m k

theorem bare_enough (s : ok 𝔸 P₁) (t : bare 𝔸 P₁ i₁) : Enough t₀ D 1 P₁ := by
  obtain ⟨k,_,u⟩ := bareData 𝔸 t
  refine ⟨by decide,?_⟩
  intro i h v
  obtain rfl := slotInject 𝔸 (lastUnique 𝔸 s k h)
  exact (u v).elim

theorem window_earlier (l : Grade t₀ (Window g b (tag D 1)) 1 P₁ a O) :
    a ≠ b := by
  rintro rfl
  obtain ⟨_,_,r,_⟩ := l
  have v := (registered_iff.mp r).2.1.1
  exact v.elim (fun t => irrefl _ (earlier t)) fun t => irrefl _ (earlier t.2)

omit [OrderedBasis D] in
theorem fitTerminal (f : fit 𝔸 d₁ P₁ H₁ P₂) (w : bare 𝔸 P₁ i₁)
    (j : post 𝔸 d₁) (k : last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁))) : P₂=H₁ := by
  obtain ⟨h,r⟩ := fitPost 𝔸 f j
  have e := slotInject 𝔸 (lastUnique 𝔸 (fitOk 𝔸 f).1 (bareData 𝔸 w).1 k)
  have m := fitBare 𝔸 f w
  rw [e,r] at m
  exact bareEq 𝔸 (fitRead 𝔸 f) m h

#print axioms bareWith_local
#print axioms fitTerminal
end GapStudy.ThreeSort.Local.Obj.BLBMS
