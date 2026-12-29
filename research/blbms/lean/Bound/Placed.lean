import Bound.JoinedHeads
/-! The partial function determined by the original and the supply. -/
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


def Placed (t : History.TrueArithmetic M) (d p s : M.N) (O U : M.N → Obj D)
    (i : M.N) (y : Obj D) :=
  (live (world D t) s i ∧ U i = y) ∨
    (∃ u, live (world D t) p u ∧ stays (world D t) d p (vertex (world D t) u) ∧
      push (world D t) d u = i ∧ O u = y)

theorem pushInj {A : World} {d p s q e u : A.N} (f : fit A d p s q)
    (l : live A p e) (k : stays A d p (vertex A e))
    (v : live A p u) (j : stays A d p (vertex A u))
    (t : push A d e = push A d u) : e=u := by
  rcases earlierTri A l v with m|m|m
  · exact (earlierNe A ((fitOrder A f k j l v).mpr m) t).elim
  · exact m
  exact (earlierNe A ((fitOrder A f j k v l).mpr m) t.symm).elim

theorem placedFn (f : fit 𝔸 d₁ P₁ H₁ P₂) (a : Available t₀ Δ d₁ H₁ O O')
    (m : AgreesBefore t₀ d₁ P₁ O O') : PartialFn (Placed t₀ d₁ P₁ H₁ O O') := by
  rintro i x y (⟨l,rfl⟩|⟨e,l,v,rfl,rfl⟩) u
  · rcases u with ⟨_,rfl⟩|⟨_,h,r,rfl,rfl⟩
    · rfl
    exact (m.overlap f a h r l).symm
  rcases u with ⟨h,rfl⟩|⟨_,h,r,w,rfl⟩
  · exact m.overlap f a l v h
  exact congrArg O (pushInj f l v h r w.symm)

omit [OrderedBasis D] in
theorem placedActive (f : fit 𝔸 d₁ P₁ H₁ P₂) (w : Placed t₀ d₁ P₁ H₁ O O' e₁ y) :
    Active 𝔸 d₁ P₂ D.B.zero e₁ := by
  rcases w with ⟨l,_⟩|⟨e,l,k,rfl,_⟩
  · exact ⟨readLive 𝔸 (fitRead 𝔸 f) l,partFeed 𝔸 f l⟩
  exact ⟨fitLive 𝔸 f k l,partPush 𝔸 f l k⟩

omit [OrderedBasis D] in
theorem placedTotal (f : fit 𝔸 d₁ P₁ H₁ P₂) (l : Active 𝔸 d₁ P₂ D.B.zero e₁)
    (O U : M.N → Obj D) : ∃ y, Placed t₀ d₁ P₁ H₁ O U e₁ y := by
  rcases supportCases f l with h|⟨e,r,w,rfl⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  exact ⟨_,.inr ⟨e,w,fitTail 𝔸 f r,rfl,rfl⟩⟩

omit [OrderedBasis D] in
theorem placedAgreement (u : ∀ e y, Placed t₀ d₁ P₁ H₁ O O' e y → y=O₁ e) :
    Kept t₀ d₁ P₁ O O₁ ∧ Agrees t₀ H₁ O' O₁ :=
  ⟨fun e l k => u _ _ (.inr ⟨e,l,k,rfl,rfl⟩),fun _ l => u _ _ (.inl ⟨l,rfl⟩)⟩

theorem assignPlaced (f : fit 𝔸 d₁ P₁ H₁ P₂) (a : Available t₀ Δ d₁ H₁ O O')
    (m : AgreesBefore t₀ d₁ P₁ O O') (l : Legal t₀ Δ P₁ O) (r : Legal t₀ Δ H₁ O') :
    ∃ V, Joined t₀ Δ d₁ P₁ H₁ P₂ O V ∧
    ∀ e y, Placed t₀ d₁ P₁ H₁ O O' e y → y=V e := by
  classical
  let V := fun e => if h : ∃ y, Placed t₀ d₁ P₁ H₁ O O' e y then h.choose else O e
  have u : ∀ e y, Placed t₀ d₁ P₁ H₁ O O' e y → y=V e := by
    intro e y h
    unfold V
    split
    · rename_i v
      exact placedFn f a m h v.choose_spec
    exact False.elim (by rename_i k; exact k ⟨_,h⟩)
  obtain ⟨w,s⟩ := placedAgreement u
  exact ⟨V,⟨f,l,r.congr s,w,a.congr f (.refl _ _ _) s⟩,u⟩

#print axioms assignPlaced
end GapStudy.ThreeSort.Local.Obj.BLBMS
