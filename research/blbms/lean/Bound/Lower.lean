import Bound.ChangeGrade
/-! A nonstar terminal head may be moved to a stable point while retaining every earlier label, even with its whole attached block. -/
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


namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem wellFormed (u : UpTo a z) (l : Admits a) (i : n=1 ∨ n=3)
    (r : Grade t₀ (Ask g) n P₁ a O) : ok 𝔸 P₁ := by
  obtain ⟨h,_,f,_⟩ := r
  obtain ⟨w,v⟩ := registered_iff.mp f
  exact (obligation_iff.mp (((R₀.ask u w i).mp v).now l)).1.1.1

theorem restore (u : UpTo a z) (v : UpTo b z) (l : Admits a) (m : Admits b) :
    Restore t₀ (Ask g) a b := by
  intro p i O O' w r T V S
  exact R₀.changeGrade u v l m (.inl rfl) (by intro e; contradiction)
    (i₁:=i) (by simpa only [ChoiceTip,if_true] using w)
    (R₀.bareHigh u l w r) T V S

theorem exchange (u : UpTo a z) (v : UpTo b z) (l : Admits a) (m : Admits b)
    (w : HeadEnd 𝔸 P₁ i₁) (r : Grade t₀ (Ask g) 3 P₁ a O)
    (T : EndsAt t₀ P₁ O' b) (V : PriorValues t₀ P₁ O O')
    (S : SameValues (Ask g) (baseLabel t₀ O (tip 𝔸 P₁)) a (Ask g) b) :
    Grade t₀ (Ask g) 3 P₁ b O' :=
  R₀.changeGrade u v l m (.inr rfl) (fun _ => R₀.restore v u m l)
    (i₁:=i₁) (by simpa only [ChoiceTip,show (3:ℕ) ≠ 1 by decide,if_false] using w) r T V S

theorem lower (u : UpTo a z) (l : Admits a)
    (w : HeadEnd 𝔸 P₁ i₁) (r : Grade t₀ (Ask g) 3 P₁ a O)
    (s : Stable (Ask g) (baseLabel t₀ O (tip 𝔸 P₁)) c a) :
    ∃ O', Grade t₀ (Ask g) 3 P₁ c O' ∧ PriorValues t₀ P₁ O O' := by
  obtain ⟨h,_,t⟩ := r.storable
  have d := (R₀.ranked u l r).congr t
  have p := t.prior.trans (d.prior c)
  exact ⟨_,R₀.exchange u (.inl (u.lower R₀.ordinal s.2.2.1)) l s.1
    w r (label_end _ _ _ _) p s.change.symm,p⟩
end Room

#print axioms Room.restore
#print axioms Room.exchange
#print axioms Room.lower
end GapStudy.ThreeSort.Local.Obj.BLBMS
