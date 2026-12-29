import Bound.Display
/-! Qualify a board by a definable invariant closed under every legal trial. -/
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

theorem coinduct (m : UpTo b z) (a : Admits b) (idx : n=1 ∨ n=3)
    (p : LocalTable W A₁)
    (sound : ∀ i f, before f b → A₁ i f →
      Enough t₀ D n i ∧ Valid t₀ G (Ask g) i (label t₀ i b f))
    (step : ∀ i f j k, before f b → before k b → A₁ i f →
      Substitute t₀ (Window g b (tag D n)) i j (label t₀ i b f) (label t₀ j b k) → A₁ j k)
    (l : before h b) (u : A₁ P₁ h) : Registered (Ask g) n P₁ b h := by
  have w := board_low a l P₁
  refine registered_iff.mpr ⟨w,(R₀.ask m w idx).mpr ?_⟩
  refine safe_of_invariant (R₀.reach m) (p.display R₀.numbers (R₀.reach m))
    (display_iff.mpr ⟨w,u⟩) ?_ ?_
  · rintro _ ⟨v,i,f,k,rfl,t⟩
    obtain ⟨r,s⟩ := sound _ _ (Obj.trans k v) t
    exact ⟨v,obligation_iff.mpr ((window_view g b n).symm.valid r (label_end _ _ _ _) s)⟩
  rintro _ _ ⟨v,i,f,k,rfl,t⟩ ⟨i',f',_,e,j,h',q,rfl,r⟩ H
  obtain ⟨rfl,rfl⟩ := board_eq.mp e
  exact display_iff.mpr ⟨H,step _ _ _ _ (Obj.trans k v) (Obj.trans q H) t r⟩

theorem invariant (m : UpTo b z) (a : Admits b)
    (p : LocalTable W A₁)
    (sound : ∀ i f, before f b → A₁ i f → Valid t₀ G (Ask g) i (label t₀ i b f))
    (step : ∀ i f j k, before f b → before k b → A₁ i f →
      Substitute t₀ (Ask g) i j (label t₀ i b f) (label t₀ j b k) → A₁ j k)
    (l : before h b) (u : A₁ P₁ h) : Registered (Ask g) 3 P₁ b h :=
  R₀.coinduct m a (.inr rfl) p
    (fun _ _ w s => ⟨enough_full _ _ _, sound _ _ w s⟩)
    (fun _ _ _ _ w v s k => step _ _ _ _ w v s
      ((window_view _ _ _).fullStep (sound _ _ w s).1.1
        (label_end _ _ _ _) (label_end _ _ _ _) k)) l u

end Room

#print axioms Room.invariant
end GapStudy.ThreeSort.Local.Obj.BLBMS
