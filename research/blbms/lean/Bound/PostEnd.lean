import Bound.MoveChange
/-! A post at the last head aligns the two tips and last events. A strictly earlier supply remains unchanged. -/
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


def Restore (t : History.TrueArithmetic M) (Δ : Oracle D) (a b : Obj D) :=
  ∀ (p i : M.N) (O O' : M.N → Obj D), bare (world D t) p i →
    Grade t Δ 1 p a O → EndsAt t p O' b → PriorValues t p O O' →
    SameValues Δ (baseLabel t O (tip (world D t) p)) a Δ b → Grade t Δ 1 p b O'

theorem finalPost {A : World} {p s q d : A.N}
    (f : fit A d p s q) (j : post A d) (m : last A p (slotE A (pivot A d))) :
    tip A s = tip A q ∧ ∀ e, last A s e → last A q e := by
  have v := (fitCut A f).2
  have l := lastRow A (fitOk A f).1 m
  rw [slotRow A,v] at l
  obtain ⟨u,h⟩ := fitPost A f j
  refine ⟨by rw [(tipMatches A f).2.1,←l,(fitTip A f).2,(fitTip A f).1],?_⟩
  intro e k
  have b := (fitLast A f m).2
  rw [pushSlot A,h] at b
  rwa [lastUnique A (fitOk A f).2.1 k (bareData A u).1]

theorem PriorValues.lower (w : PriorValues t₀ P₁ O O') (u : subread 𝔸 P₁ P₂)
    (l : Ranked t₀ P₁ O) (v : EndsAt t₀ P₁ O a) (m : EndsAt t₀ P₂ O c)
    (k : mem c a) : Agrees t₀ P₂ O O' := by
  intro e h
  refine w _ (readLive 𝔸 u h) ?_
  intro r
  have f := (l.restrict u).upto m h
  rw [v _ r] at f
  exact no_self a ((show UpTo c a from .inl k).lower (l.endAdmit v).ord
    (f.resolve_right (fun d => no_self a (d.symm ▸ k))))

omit [OrderedBasis D] in
theorem PriorValues.restrict (w : PriorValues t₀ P₁ O O') (u : subread 𝔸 P₁ P₂)
    (f : ∀ e, last 𝔸 P₂ e → last 𝔸 P₁ e) : PriorValues t₀ P₂ O O' := by
  intro e h n
  obtain ⟨r,k⟩ := finalEvent 𝔸 (readOk 𝔸 u).2
  refine w _ (readLive 𝔸 u h) ?_
  intro m
  exact n ((lastUnique 𝔸 (readOk 𝔸 u).1 (f _ k) m) ▸ k)

theorem Change.post (s : Change t₀ Δ P₁ O O₁ a b)
    (k : Kept t₀ d₁ P₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (r : PriorValues t₀ P₂ O' O₂) (v : EndsAt t₀ P₂ O₂ b)
    (j : post 𝔸 d₁) (m : last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁)))
    (h : Grade t₀ Δ 1 H₁ a O') (z : Restore t₀ Δ a b) :
    Grade t₀ Δ 1 H₁ b O₂ := by
  obtain ⟨w,p⟩ := finalPost f j m
  refine z _ _ _ _ (fitPost 𝔸 f j).1 h (fun e t => v _ (p _ t))
    (r.restrict (fitRead 𝔸 f) p) ?_
  rw [w,←k.tip_eq f]
  exact s.same

#print axioms Change.post
#print axioms PriorValues.lower
end GapStudy.ThreeSort.Local.Obj.BLBMS
