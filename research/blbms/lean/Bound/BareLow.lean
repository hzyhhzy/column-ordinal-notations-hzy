import Bound.BareGuard
/-! For a terminal bare head the full test implies the lower one. -/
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

theorem bareLow (m : UpTo b z) (a : Admits b) (s : bare 𝔸 P₁ i₁)
    (r : Grade t₀ (Ask g) 3 P₁ b O) : Grade t₀ (Ask g) 1 P₁ b O := by
  obtain ⟨h,l,f,u⟩ := r
  refine ⟨h,l,?_,u⟩
  refine R₀.coinduct m a (.inl rfl)
    (bareWith_local R₀.numbers R₀.table (R₀.reach m) 3) ?_ ?_ l ⟨⟨_,s⟩,f.grade _⟩
  · rintro i k w ⟨⟨j,t⟩,r⟩
    have v := R₀.full m a r
    exact ⟨bare_enough v.1.1.1 t,v⟩
  rintro i k j v _ w ⟨⟨x,t⟩,r⟩ ⟨q,d,p,e,g₁,y⟩
  have h := fitBare 𝔸 e t
  have R := R₀.ranked m a r
  have z : post 𝔸 d → last 𝔸 i (slotE 𝔸 (pivot 𝔸 d)) → 1 < 1 := by
    intro u k
    have j := (y.resolve_right (fun h => h.1 u)).2
    exact (window_earlier j (label_last k)).elim
  have i' := window_view g b 1
  exact ⟨⟨_,h⟩,R₀.step m a r
    ⟨i'.legal (bare_enough q.1.1 h) (label_end _ _ _ _) q,d,p,e,g₁,
     i'.available e R (label_end _ _ _ _) (by decide) z y⟩
    ⟨v,w,Agrees.refl _ _ _⟩⟩
end Room

#print axioms Room.bareLow
end GapStudy.ThreeSort.Local.Obj.BLBMS
