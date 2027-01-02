import Bound.Limits
/-! Reading the completed table through a recursion window. -/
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


def VisibleAt (Δ Θ : Oracle D) (b : Obj D) (n : ℕ) :=
  Across Δ Θ b ∧ ∀ i, i < n → ∀ x, before x b → (Δ b (tag D i) x ↔ Θ b (tag D i) x)

theorem window_view (g b : Obj D) (n : ℕ) : VisibleAt (Window g b (tag D n)) (Ask g) b n :=
  ⟨across_window _ _ _,fun _ k _ l => in_window k l⟩

namespace VisibleAt
variable (U₀ : VisibleAt Δ Θ b n)
include U₀

theorem symm : VisibleAt Θ Δ b n :=
  ⟨U₀.1.symm,fun _ y _ h => (U₀.2 _ y _ h).symm⟩

theorem row (v : mem a b ∨ a=b ∧ m < n) (l : before x a) :
    Δ a (tag D m) x ↔ Θ a (tag D m) x := by
  rcases v with t | ⟨rfl,t⟩
  · exact U₀.1 _ t _ _ l
  exact U₀.2 _ t _ l

theorem runs (i : 0 < n) (v : UpTo a b) (p : Obj D) : SameValues Δ p a Θ a := by
  intro j _ x
  rw [run_iff,run_iff]
  exact and_congr_right fun h => U₀.row (v.imp_right fun e => ⟨e,i⟩) h

theorem stable (i : 0 < n) (o : Ordinal b) (v : UpTo a b)
    (c : Stable Δ p x a) : Stable Θ p x a := by
  refine ⟨c.1,c.2.1,c.2.2.1,?_⟩
  intro j u y l
  exact (U₀.1.run (v.lower o c.2.2.1)).symm.trans
    ((c.2.2.2 _ u _ l).trans (U₀.runs i v p j u y))

theorem entry (i : 0 < n) (o : Ordinal b) (v : UpTo a b)
    (c : EntryPoint Δ p a) : EntryPoint Θ p a := by
  obtain ⟨x,l,m⟩ := c
  exact ⟨x,l,U₀.stable i o v m⟩

theorem strong (i : 0 < n) (u : mem a b) (v : mem c b ∨ c=b ∧ 2 < n)
    (l : before p q) (d : Strong Δ p a q c) : Strong Θ p a q c := by
  intro x k y m h
  have w := U₀.runs i (show UpTo c b from v.imp_right And.left) q
  have t := ((U₀.runs i (.inl u) p).along w l).mpr h
  exact (U₀.1 a u 2 _ k).symm.trans ((d x k y m t).trans (U₀.row v m))

theorem grade (u : mem a b ∨ a=b ∧ m < n) (h : Grade t₀ Δ m P₁ a O) :
    Grade t₀ Θ m P₁ a O := by
  obtain ⟨v,l,p,t⟩ := h
  obtain ⟨w,e⟩ := registered_iff.mp p
  exact ⟨_,l,registered_iff.mpr ⟨w,(U₀.row u w).mp e⟩,t⟩

end VisibleAt

#print axioms VisibleAt.grade
end GapStudy.ThreeSort.Local.Obj.BLBMS
