import Bound.ReadLaws
import Bound.Valuation
/-! Label conditions depend only on active events. In a shorter
reading the entry condition can disappear but cannot be introduced. -/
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


omit [OrderedBasis D] in
theorem Agrees.refl (t : History.TrueArithmetic M) (p : M.N) (O : M.N → Obj D) :
    Agrees t p O O := fun _ _ => rfl

omit [OrderedBasis D] in
theorem Agrees.symm (h : Agrees t₀ P₁ O O') : Agrees t₀ P₁ O' O :=
  fun _ l => (h _ l).symm

omit [OrderedBasis D] in
theorem Agrees.trans (h : Agrees t₀ P₁ O O₁) (m : Agrees t₀ P₁ O₁ O₂) :
    Agrees t₀ P₁ O O₂ := fun _ l => (h _ l).trans (m _ l)

omit [OrderedBasis D] in
theorem Agrees.restrict (h : Agrees t₀ P₁ O O') (s : subread 𝔸 P₁ P₂) :
    Agrees t₀ P₂ O O' := fun _ l => h _ (readLive 𝔸 s l)

theorem Ranked.restrict (h : Ranked t₀ P₁ O) (s : subread 𝔸 P₁ P₂) :
    Ranked t₀ P₂ O :=
  ⟨(readOk 𝔸 s).2,fun _ l => h.2.1 _ (readLive 𝔸 s l),
    fun _ l _ m t => h.2.2 _ (readLive 𝔸 s l) _ (readLive 𝔸 s m)
      ((readOrder 𝔸 s l m).mpr t)⟩

theorem Ranked.congr (h : Ranked t₀ P₁ O) (d : Agrees t₀ P₁ O O') :
    Ranked t₀ P₁ O' := by
  refine ⟨h.1,?_,?_⟩
  · intro i l; rw [←d _ l]; exact h.2.1 i l
  intro i l j m t; rw [←d _ l,←d _ m]; exact h.2.2 i l j m t

theorem Legal.restrict (h : Legal t₀ Δ P₁ O) (s : subread 𝔸 P₁ P₂) :
    Legal t₀ Δ P₂ O := by
  refine ⟨h.1.restrict s,?_,?_⟩
  · intro i l j m t
    rw [←readSite 𝔸 s l]
    exact h.2.1 _ (readLive 𝔸 s l) _ (readLive 𝔸 s m) ((readOrder 𝔸 s m l).mpr t)
  intro i l u
  have a := h.2.2 _ (readLive 𝔸 s l) (readHead 𝔸 s u)
  obtain ⟨z,r,v,w⟩ := readPointer 𝔸 s u
  unfold AtVertex Connected CarriesHeads at a ⊢
  rw [z,r,v,w] at a
  exact ⟨⟨a.1.1,fun _ q m _ b => a.1.2 _ (readHeads 𝔸 s q) m _ (readStar 𝔸 s b)⟩,
    a.2.1,fun t => a.2.2 (readEnter 𝔸 s t)⟩

theorem Legal.congr (h : Legal t₀ Δ P₁ O) (d : Agrees t₀ P₁ O O') :
    Legal t₀ Δ P₁ O' := by
  refine ⟨h.1.congr d,?_,?_⟩
  · intro i l j m t
    unfold baseLabel atLabel
    rw [←d _ (liveSite 𝔸 l),←d _ l,←d _ m]
    exact h.2.1 _ l _ m t
  intro i l u
  have a := h.2.2 _ l u
  have e := h.1.1
  have g := goalLive 𝔸 e l u
  have r := liveSite 𝔸 g
  rw [goalSite 𝔸 e u] at r
  have j := liveSite 𝔸 l
  rw [headSite 𝔸 u] at j
  unfold AtVertex Connected CarriesHeads baseLabel atLabel
  rw [←d _ l,←d _ r,←d _ g,←d _ j]
  refine ⟨⟨a.1.1,?_⟩,a.2⟩
  intro k v t y q
  have m := friendLive 𝔸 e l u v
  rw [←d _ m,←d _ (starsLive 𝔸 e m q)]
  exact a.1.2 _ v t _ q

theorem Legal.project (h : Legal t₀ Δ P₁ O) (s : subread 𝔸 P₁ P₂)
    (d : Agrees t₀ P₂ O O') : Legal t₀ Δ P₂ O' := (h.restrict s).congr d

#print axioms Legal.project
end GapStudy.ThreeSort.Local.Obj.BLBMS
