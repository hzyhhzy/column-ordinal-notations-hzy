import Bound.PriorValues
/-! A test for relabelling an unstarred terminal head. The computed values at its base are required to agree in both directions. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
     {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v w : X → Obj D}

variable {g h G i j k : Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)

variable {δ : X → Oracle D} {m n : ℕ}
variable {F : Obj D → Obj D → Obj D → Prop}
variable {E : Engine W} {V : Obj D → Obj D → Prop}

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


omit [OrderedBasis D] in
theorem endSite (s : ok 𝔸 P₁) (m : last 𝔸 P₁ (slotE 𝔸 i₁)) :
    siteOf 𝔸 P₁ i₁ = tip 𝔸 P₁ := by
  rw [←slotRow 𝔸,lastRow 𝔸 s m]

structure Change (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N)
    (O O' : M.N → Obj D) (a b : Obj D) : Prop where
  head : ∃ i, HeadEnd (world D t) p i
  left : EndsAt t p O a
  right : EndsAt t p O' b
  old : PriorValues t p O O'
  top : Admits b
  same : SameValues Δ (baseLabel t O (tip (world D t) p)) a Δ b

theorem Ranked.prior_of_lt (r : Ranked t₀ P₁ O) (l : live 𝔸 P₁ e₁)
    (m : live 𝔸 P₁ e₂) (h : before (O e₁) (O e₂)) : ¬last 𝔸 P₁ e₁ := by
  intro v
  rcases lastCases 𝔸 r.1 v m with e|d
  · rw [e] at h; exact irrefl _ h
  exact irrefl _ (Obj.trans h (earlier (r.ascend m l d)))

namespace Change
variable (C₀ : Change t₀ Δ P₁ O O' a b)
include C₀

theorem equal (s : ok 𝔸 P₁) (l : live 𝔸 P₁ (slotE 𝔸 i₁)) :
    SameValues Δ (baseLabel t₀ O (siteOf 𝔸 P₁ i₁)) (atLabel t₀ O i₁) Δ (atLabel t₀ O' i₁) := by
  unfold atLabel
  by_cases m : last 𝔸 P₁ (slotE 𝔸 i₁)
  · rw [endSite s m,C₀.left _ m,C₀.right _ m]; exact C₀.same
  rw [C₀.old _ l m]
  exact same_refl _ _ _

theorem triangle (s : ok 𝔸 P₁) (v : Triangle t₀ Δ P₁ O) : Triangle t₀ Δ P₁ O' := by
  intro i l e m u
  rw [←C₀.old _ m (beforeLast s m l u),←C₀.old.base s l]
  exact (C₀.equal s l).hull.mp (v i l e m u)

theorem ranked (v : Legal t₀ Δ P₁ O) : Ranked t₀ P₁ O' := by
  have r := v.1
  have h : ∀ e, live 𝔸 P₁ e → Admits (O' e) := by
    intro e m
    by_cases k : last 𝔸 P₁ e
    · rw [C₀.right _ k]; exact C₀.top
    rw [←C₀.old _ m k]; exact r.admissibleAt m
  refine ⟨r.1,h,?_⟩
  intro i l j m t
  by_cases k : last 𝔸 P₁ j
  · obtain ⟨u,f⟩ := C₀.head
    obtain rfl := lastUnique 𝔸 r.1 k f.1
    exact (ord_before (h _ l).ord (h _ m).ord).mp
      (C₀.triangle r.1 v.2.1 _ m _ l t).low
  rw [←C₀.old _ l (beforeLast r.1 l m t),←C₀.old _ m k]
  exact r.ascend l m t
end Change

#print axioms Change.ranked
end GapStudy.ThreeSort.Local.Obj.BLBMS
