import Bound.ChangeValid
/-! A trial preserves the terminal column label, and can be read at a second last value. -/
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


theorem HeadEnd.image {A : World} {p q s d i : A.N}
    (m : HeadEnd A p i) (k : fit A d p s q) : HeadEnd A q (send A d i) := by
  have e := (fitLast A k m.1).2
  rw [pushSlot A] at e
  obtain ⟨l,v⟩ := tipHead A k m.1 m.2.1
  exact ⟨e,l,mt v.mpr m.2.2⟩

theorem tipLive {A : World} {p : A.N} (s : ok A p) : live A p (startE A (tip A p)) := by
  obtain ⟨e,t⟩ := finalEvent A s
  have k := liveBase A (last_live A _ _ s t)
  rwa [lastRow A s t] at k

omit [OrderedBasis D] in
theorem Kept.tip_eq (k : Kept t₀ d₁ P₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂) :
    baseLabel t₀ O (tip 𝔸 P₁) = baseLabel t₀ O' (tip 𝔸 P₂) := by
  obtain ⟨u,v,_⟩ := tipMatches 𝔸 f
  have m := k _ (tipLive (fitOk 𝔸 f).1) (by rw [startVertex 𝔸]; exact u)
  unfold baseLabel
  rwa [v,←pushStart 𝔸]

theorem not_last_image {A : World} {p q s d e : A.N}
    (f : fit A d p s q) (l : live A p e) (t : stays A d p (vertex A e))
    (n : ¬last A p e) : ¬last A q (push A d e) := by
  obtain ⟨u,h⟩ := finalEvent A (fitOk A f).1
  have k := fitTail A f (fitLast A f h).1
  have w := last_live A _ _ (fitOk A f).1 h
  exact beforeLast (fitOk A f).2.2 (fitLive A f t l) (fitLive A f k w)
    ((fitOrder A f t k l w).mpr (toLast (fitOk A f).1 l n h))

omit [OrderedBasis D] in
theorem Kept.change (k : Kept t₀ d₁ P₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (l : PriorValues t₀ P₁ O O₁) (r : PriorValues t₀ P₂ O' O₂)
    (u : EndsAt t₀ P₁ O₁ b) (v : EndsAt t₀ P₂ O₂ b) :
    Kept t₀ d₁ P₁ O₁ O₂ := by
  intro e m t
  by_cases n : last 𝔸 P₁ e
  · exact (u _ n).trans (v _ (fitLast 𝔸 f n).2).symm
  rw [←l _ m n,←r _ (fitLive 𝔸 f t m) (not_last_image f m t n)]
  exact k _ m t

theorem Change.target (s : Change t₀ Δ P₁ O O₁ a b)
    (k : Kept t₀ d₁ P₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (r : PriorValues t₀ P₂ O' O₂) (v : EndsAt t₀ P₂ O₂ b) :
    Change t₀ Δ P₂ O' O₂ a b := by
  obtain ⟨i,h⟩ := s.head
  refine ⟨⟨_,h.image f⟩,k.ends f s.left,v,r,s.top,?_⟩
  rw [←k.tip_eq f]
  exact s.same

#print axioms Kept.change
#print axioms Change.target
end GapStudy.ThreeSort.Local.Obj.BLBMS
