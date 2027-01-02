import Bound.ReadBack
import Bound.FitLaws
/-! Invariance under recoding, and compatibility with each
available recursion slot. -/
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
theorem Kept.congr (m : fit 𝔸 d₁ P₁ H₁ P₂) (v : Kept t₀ d₁ P₁ O O')
    (l : Agrees t₀ P₁ O O₁) (r : Agrees t₀ P₂ O' O₂) :
    Kept t₀ d₁ P₁ O₁ O₂ := fun _ h k =>
  (l _ h).symm.trans ((v _ h k).trans (r _ (fitLive 𝔸 m k h)))

omit [OrderedBasis D] in
theorem sourceLive (m : fit 𝔸 d₁ P₁ H₁ P₂) : live 𝔸 P₁ (startE 𝔸 (source 𝔸 d₁)) := by
  rw [←(fitCut 𝔸 m).2]
  exact liveSite 𝔸 (fitCut 𝔸 m).1

theorem Available.congr (m : fit 𝔸 d₁ P₁ H₁ P₂) (v : Available t₀ Δ d₁ H₁ O O')
    (l : Agrees t₀ P₁ O O₁) (r : Agrees t₀ H₁ O' O₂) :
    Available t₀ Δ d₁ H₁ O₁ O₂ := by
  unfold Available atLabel baseLabel
  rw [←l _ (fitCut 𝔸 m).1,←l _ (sourceLive m)]
  rcases v with ⟨p,h⟩|⟨p,c,t,h,u⟩
  · exact .inl ⟨p,h.congr r⟩
  refine .inr ⟨p,c,t,h.congr r,?_⟩
  intro e k
  rw [←r e k]
  exact u _ k

theorem Substitute.congr (v : Substitute t₀ Δ P₁ P₂ O O')
    (l : Agrees t₀ P₁ O O₁) (r : Agrees t₀ P₂ O' O₂) :
    Substitute t₀ Δ P₁ P₂ O₁ O₂ := by
  obtain ⟨h,d,s,m,w,k⟩ := v
  exact ⟨h.congr r,_,_,m,w.congr m l r,k.congr m l (r.restrict (fitRead 𝔸 m))⟩

theorem VisibleAt.available (u : VisibleAt Δ Θ b n)
    (m : fit 𝔸 d₁ P₁ H₁ P₂) (l : Ranked t₀ P₁ O) (r : EndsAt t₀ P₁ O b)
    (i : 0 < n) (z : post 𝔸 d₁ → last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁)) → 1 < n)
    (v : Available t₀ Δ d₁ H₁ O O') : Available t₀ Θ d₁ H₁ O O' := by
  have k := (fitCut 𝔸 m).1
  have s := l.upto r k
  rcases v with ⟨p,h⟩|⟨p,c,t,h,f⟩
  · left
    refine ⟨p,u.grade ?_ h⟩
    by_cases j : last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁))
    · exact .inr ⟨r _ j,z p j⟩
    exact .inl (l.below r k j)
  exact .inr ⟨p,c,t,u.grade (.inl (s.lower (l.endAdmit r).ord t)) h,
    fun e j => (u.runs i s _).hull.mp (f _ j)⟩

theorem VisibleAt.fullStep (u : VisibleAt Δ Θ b 3)
    (l : Ranked t₀ P₁ O) (r : EndsAt t₀ P₁ O b) (t : EndsAt t₀ P₂ O' b)
    (v : Substitute t₀ Δ P₁ P₂ O O') : Substitute t₀ Θ P₁ P₂ O O' := by
  obtain ⟨h,d,s,m,w,k⟩ := v
  exact ⟨u.legal (enough_full _ _ _) t h,_,_,m,w,
    u.available m l r (by decide) (fun _ _ => by decide) k⟩

omit [OrderedBasis D] in
theorem Kept.ends (m : fit 𝔸 d₁ P₁ H₁ P₂) (v : Kept t₀ d₁ P₁ O O')
    (l : EndsAt t₀ P₁ O b) : EndsAt t₀ P₂ O' b := by
  obtain ⟨e,u⟩ := finalEvent 𝔸 (fitOk 𝔸 m).1
  obtain ⟨k,h⟩ := fitLast 𝔸 m u
  intro f d
  rw [lastUnique 𝔸 (fitOk 𝔸 m).2.2 d h,←v e (last_live 𝔸 _ _ (fitOk 𝔸 m).1 u)
    (fitTail 𝔸 m k)]
  exact l _ u

theorem Substitute.ends (v : Substitute t₀ Δ P₁ P₂ O O')
    (l : EndsAt t₀ P₁ O b) : EndsAt t₀ P₂ O' b := by
  obtain ⟨_,_,_,m,w,_⟩ := v
  exact w.ends m l

#print axioms VisibleAt.fullStep
end GapStudy.ThreeSort.Local.Obj.BLBMS
