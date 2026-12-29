import Bound.EndChange
/-! All arc, all-star, entry and prefix requirements survive a permitted change of last value. -/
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


namespace Change
variable (C₀ : Change t₀ Δ P₁ O O' a b)
include C₀

theorem legal (v : Legal t₀ Δ P₁ O) : Legal t₀ Δ P₁ O' := by
  have r := v.1
  refine ⟨C₀.ranked v,C₀.triangle r.1 v.2.1,?_⟩
  intro i l u
  have A := v.2.2 i l u
  have m := liveSite 𝔸 l
  have E := C₀.old.base r.1 l
  have T := C₀.equal r.1 l
  rw [headSite 𝔸 u] at E T m
  have g := goalLive 𝔸 r.1 l u
  have d := C₀.old.base r.1 g
  rw [goalSite 𝔸 r.1 u] at d
  have e : atLabel t₀ O (destOf 𝔸 P₁ i) = atLabel t₀ O' (destOf 𝔸 P₁ i) :=
    C₀.old _ g (beforeLast r.1 g m (goalBefore 𝔸 r.1 l u))
  have w := earlier (r.bases l u)
  have s := same_refl Δ (baseLabel t₀ O (parentOf 𝔸 P₁ i)) (atLabel t₀ O (destOf 𝔸 P₁ i))
  unfold AtVertex Connected CarriesHeads
  rw [←E,←d,←e]
  refine ⟨⟨(s.arc T w).mp A.1.1,?_⟩,?_,?_⟩
  · intro k h n y f
    have W := A.1.2 k h n y f
    have j := friendLive 𝔸 r.1 l u h
    have z := starsLive 𝔸 r.1 j f
    have H : atLabel t₀ O k = atLabel t₀ O' k :=
      C₀.old _ j (r.prior_of_lt j l (Along.low W).2)
    have L : atLabel t₀ O y = atLabel t₀ O' y :=
      C₀.old _ z (r.prior_of_lt z g (Along.low W).1)
    rw [←H,←L]
    exact (s.along T w).mp W
  · intro h
    have k : ¬last 𝔸 P₁ (slotE 𝔸 i) := by
      intro k
      obtain ⟨j,f⟩ := C₀.head
      obtain rfl := slotInject 𝔸 (lastUnique 𝔸 r.1 k f.1)
      exact f.2.2 h
    rw [←show atLabel t₀ O i = atLabel t₀ O' i from C₀.old _ l k]
    exact A.2.1 h
  intro h
  rw [←show atLabel t₀ O i = atLabel t₀ O' i from
    C₀.old _ l (fun d => headTerminal 𝔸 r.1 d h)]
  exact A.2.2 h

theorem valid (v : Valid t₀ G Δ P₁ O) : Valid t₀ G Δ P₁ O' :=
  ⟨C₀.legal v.1,v.2.1,C₀.old.grades v.1.1.1 v.2.2⟩

theorem back (s : ok 𝔸 P₁) (v : Admits a) : Change t₀ Δ P₁ O' O b a := by
  obtain ⟨i,h⟩ := C₀.head
  refine ⟨C₀.head,C₀.right,C₀.left,C₀.old.symm,v,?_⟩
  rw [←C₀.old.head s h]
  exact C₀.same.symm
end Change

#print axioms Change.valid
end GapStudy.ThreeSort.Local.Obj.BLBMS
