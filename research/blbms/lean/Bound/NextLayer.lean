import Bound.PartnerLift
/-! Moving the vertex threshold forward can add only the slot at the threshold. Active column beginnings are already present. -/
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


abbrev NeedSlot (A : World) (d p n : A.N) :=
  live A p (slotE A n) ∧ ¬chosen A d p n n

section
variable {A₀ : World} {d p₀ i n₀ : A₀.N}

theorem chosen_next (m : chosen A₀ d p₀ n₀ i) : chosen A₀ d p₀ (A₀.raw.S n₀) i :=
  (atSucc A₀).mpr (.inl m)

theorem Active.next (m : Active A₀ d p₀ n₀ i) : Active A₀ d p₀ (A₀.raw.S n₀) i :=
  ⟨m.1,chosen_next m.2⟩

theorem FixedSlot.next (m : FixedSlot A₀ d p₀ n₀ i) :
    FixedSlot A₀ d p₀ (A₀.raw.S n₀) i := ⟨m.1,chosen_next m.2⟩

theorem FixedSlot.pull (v : FixedSlot A₀ d p₀ (A₀.raw.S n₀) i) :
    FixedSlot A₀ d p₀ n₀ i ∨ i=n₀ ∧ NeedSlot A₀ d p₀ n₀ := by
  by_cases h : chosen A₀ d p₀ n₀ i
  · exact .inl ⟨v.1,h⟩
  obtain rfl := ((atSucc A₀).mp v.2).resolve_left h
  exact .inr ⟨rfl,v.1,h⟩
end

theorem Increasing.pull (r : Increasing t₀ d₁ P₁ n₁ O)
    (v : Active 𝔸 d₁ P₁ ((𝔸).raw.S n₁) e₁) :
    Active 𝔸 d₁ P₁ n₁ e₁ ∨ e₁=slotE 𝔸 n₁ ∧ NeedSlot 𝔸 d₁ P₁ n₁ := by
  rcases splitEvent 𝔸 v.1 with h|h
  · left
    rw [h] at v ⊢
    exact r.root v.1
  have k : FixedSlot 𝔸 d₁ P₁ ((𝔸).raw.S n₁) (vertex 𝔸 e₁) :=
    ⟨h ▸ v.1,v.2⟩
  rcases FixedSlot.pull (A₀:=𝔸) (n₀:=n₁) k with t|⟨e,t⟩
  · exact .inl ⟨v.1,t.2⟩
  exact .inr ⟨h.trans (congrArg _ e),t⟩

def AddedPartners (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N)
    (O : M.N → Obj D) :=
  ∀ k, FixedSlot (world D t) d p n k → isHead (world D t) p k →
    headsAt (world D t) p (ownerOf (world D t) p k) n → M.pred lessIndex n k →
    ∀ u, stars (world D t) p n (parentOf (world D t) p k) u →
      chosen (world D t) d p n u ∧
      Sends Δ (baseLabel t O (parentOf (world D t) p k))
        (atLabel t O (destOf (world D t) p k))
        (baseLabel t O (ownerOf (world D t) p k)) (atLabel t O k)
        (atLabel t O u) (atLabel t O n)

theorem Layer.advance (L₀ : Layer t₀ Δ d₁ P₁ n₁ O)
    (u : Increasing t₀ d₁ P₁ ((𝔸).raw.S n₁) O)
    (v : Corners t₀ Δ d₁ P₁ ((𝔸).raw.S n₁) O)
    (a : NeedSlot 𝔸 d₁ P₁ n₁ → Tied t₀ Δ d₁ P₁ ((𝔸).raw.S n₁) O n₁)
    (b : NeedSlot 𝔸 d₁ P₁ n₁ → AddedPartners t₀ Δ d₁ P₁ n₁ O) :
    Layer t₀ Δ d₁ P₁ ((𝔸).raw.S n₁) O := by
  refine ⟨u,v,?_⟩
  intro i l h
  rcases FixedSlot.pull (A₀:=𝔸) (n₀:=n₁) l with m|⟨rfl,s⟩
  · have t := L₀.2.2 i m h
    refine ⟨⟨chosen_next t.1.1,t.1.2.1,?_⟩,t.2⟩
    intro j d k e y r
    have w : FixedSlot 𝔸 d₁ P₁ ((𝔸).raw.S n₁) j :=
      ⟨friendLive 𝔸 L₀.1.1 m.1 h k,d⟩
    rcases FixedSlot.pull (A₀:=𝔸) (n₀:=n₁) w with p|⟨rfl,p⟩
    · exact (t.1.2.2 j p.2 k e y r).imp_left chosen_next
    exact (b p _ m h k e y r).imp_left chosen_next
  exact a s

theorem Layer.skip (L₀ : Layer t₀ Δ d₁ P₁ n₁ O) (s : ¬NeedSlot 𝔸 d₁ P₁ n₁) :
    Layer t₀ Δ d₁ P₁ ((𝔸).raw.S n₁) O := by
  have r := L₀.1
  have f : ∀ i, Active 𝔸 d₁ P₁ ((𝔸).raw.S n₁) i → Active 𝔸 d₁ P₁ n₁ i :=
    fun _ m => (r.pull m).resolve_right (fun h => s h.2)
  exact L₀.advance
    ⟨r.1,fun _ h => chosen_next (r.2.1 _ h),fun _ h => (r.atEnd h).next,
      fun _ h => r.admissibleAt (f _ h),fun _ h _ w => r.ascend (f _ h) (f _ w)⟩
    (fun _ h _ w => L₀.2.1 _ (f _ h.active).slot _ (f _ w))
    (fun h => (s h).elim) (fun h => (s h).elim)

#print axioms Layer.advance
#print axioms Layer.skip
end GapStudy.ThreeSort.Local.Obj.BLBMS
