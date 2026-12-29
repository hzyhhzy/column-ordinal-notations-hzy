import Bound.PreQuery
/-! Post-cut supply from a stronger arc and a bare witness at the receiving label. -/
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


namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem askLow (m : UpTo b z) (v : before (board P₁ k) b)
    (r : Grade t₀ (Ask g) 1 P₁ b O) (t : Fulfills t₀ P₁ k O) :
    Ask g b (tag D 2) (board P₁ k) := by
  obtain ⟨h,_,w,u⟩ := r
  exact (R₀.postQuery m v).mpr ⟨_,w,t.congr u⟩

theorem postCut (m : UpTo x z) (a : Admits x)
    (w : Grade t₀ (Ask g) 3 P₁ x O) (f : fit 𝔸 d₁ P₁ H₁ P₂) (u : post 𝔸 d₁)
    (J : Shift (engine W t₀) g (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b (cutBase t₀ d₁ O))
    (s : Strong (Ask g) (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b)
    (n : UpTo b z) (t : Grade t₀ (Ask g) 1 H₁ b O')
    (r : MapsAhead t₀ (Ask g) d₁ P₁ O O' (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b) :
    ∃ V, Grade t₀ (Ask g) 3 P₂ x V ∧ Kept t₀ d₁ P₁ O V := by
  have d := R₀.ranked m a w
  have z' := m.trans R₀.ordinal (d.upto (w.ends d.1) (fitCut 𝔸 f).1)
  obtain ⟨h,j,v,i,o⟩ := mapQuery J f (R₀.reach m) w.storable J.right.here t.storable r
  obtain ⟨l,k⟩ := Along.low v
  have y := (s _ l _ k v).mpr (R₀.askLow n k t o)
  obtain ⟨p,e,g'⟩ := (R₀.postQuery z' l).mp y
  have G' := e.grade t₀
  have L := R₀.checked z' J.left.top (R₀.bareHigh z' J.left.top (fitPost 𝔸 f u).1 G')
  obtain ⟨V,B,o',_⟩ := R₀.splice m a w f L (.inl ⟨u,G'⟩) ((fulfills_iff f i).mp g')
  exact ⟨V,B,o'⟩
end Room

#print axioms Room.postCut
end GapStudy.ThreeSort.Local.Obj.BLBMS
