import Bound.PostEnd
/-! Reflect a legal substitution through a change of last value. Only terminal posts need the additional bare-head argument. -/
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


theorem Change.reflect (s : Change t₀ Δ P₁ O O₁ a b)
    (r : Ranked t₀ P₁ O) (u : Legal t₀ Δ P₂ O')
    (f : fit 𝔸 d₁ P₁ H₁ P₂) (k : Kept t₀ d₁ P₁ O O')
    (h : Available t₀ Δ d₁ H₁ O O')
    (e : PriorValues t₀ P₂ O' O₂) (v : EndsAt t₀ P₂ O₂ b)
    (z : _root_.BLBMS.Numeric.post 𝔸 d₁ → last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁)) → Restore t₀ Δ a b) :
    Substitute t₀ Δ P₁ P₂ O₁ O₂ := by
  have C := s.target k f e v
  refine ⟨C.legal u,_,_,f,k.change f s.old e s.right v,?_⟩
  obtain ⟨l,t⟩ := fitCut 𝔸 f
  have L := fitRead 𝔸 f
  have R := (fitOk 𝔸 f).2.1
  rcases h with ⟨j,g⟩|⟨j,c,d,g,H⟩
  · refine .inl ⟨j,?_⟩
    by_cases m : last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁))
    · unfold atLabel at g ⊢
      rw [s.left _ m] at g
      rw [s.right _ m]
      exact s.post k f e v j m g (z j m)
    have V := e.lower L u.1 C.left (g.ends R) (r.below s.left l m)
    unfold atLabel
    rw [←s.old _ l m]
    exact g.congr V
  have V := e.lower L u.1 C.left (g.ends R)
    ((r.upto s.left l).lower (r.endAdmit s.left).ord d)
  have B := s.old.base r.1 l
  have T := s.equal r.1 l
  rw [t] at T B
  have X : ∀ i, live 𝔸 H₁ i →
      InHull Δ (baseLabel t₀ O₁ (source 𝔸 d₁)) (atLabel t₀ O₁ (pivot 𝔸 d₁)) (O₂ i) := by
    intro i m
    rw [←V _ m,←B]
    exact T.hull.mp (H i m)
  refine .inr ⟨j,c,?_,g.congr V,X⟩
  obtain ⟨i,m⟩ := finalEvent 𝔸 R
  have U := last_live 𝔸 _ _ R m
  have A := u.1.admissibleAt (readLive 𝔸 L U)
  rw [g.end_eq R m] at A
  have B' := (X _ U).low
  rw [←V _ U,g.end_eq R m] at B'
  have D' : Admits (atLabel t₀ O₁ (pivot 𝔸 d₁)) := by
    unfold atLabel
    by_cases t : last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁))
    · rw [s.right _ t]; exact s.top
    rw [←s.old _ l t]
    exact r.admissibleAt l
  exact (ord_before A.ord D'.ord).mp B'

#print axioms Change.reflect
end GapStudy.ThreeSort.Local.Obj.BLBMS
