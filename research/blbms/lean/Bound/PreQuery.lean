import Bound.QueryMap
/-! Pre-cut supply, including all its labels in the required hull. -/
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


noncomputable abbrev cutBase (t : History.TrueArithmetic M) (d : M.N) (O : M.N → Obj D) :=
  baseLabel t O (source (world D t) d)

noncomputable abbrev cutLabel (t : History.TrueArithmetic M) (d : M.N) (O : M.N → Obj D) :=
  atLabel t O (pivot (world D t) d)

theorem Point.label_mem (P : Point (engine W t₀) g p a)
    (w : InHull (Ask g) p a (pair c (board P₁ h)))
    (_l : live 𝔸 P₁ e₁) :
    InHull (Ask g) p a (label t₀ P₁ c h e₁) := by
  obtain ⟨j,u⟩ := P.project (engine_static _ _) w
  rcases label_cases t₀ P₁ c h e₁ with v|⟨_,k⟩
  · exact P.lookup (engine_static _ _) (P.project (engine_static _ _) u).2 (nat_mem _ _) v.2
  rw [k]; exact j

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem readPre (f : fit 𝔸 d₁ P₁ H₁ P₂) (u : ¬post 𝔸 d₁)
    (P : Point (engine W t₀) g (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O))
    (m : UpTo (cutLabel t₀ d₁ O) z)
    (v : Exact h (Required t₀ d₁ P₁ O))
    (w : InHull (Ask g) (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) j)
    (t : Offer (Query t₀) (Ask g) (cutLabel t₀ d₁ O) (board H₁ h) j) :
    ∃ U, Legal t₀ (Ask g) H₁ U ∧ Available t₀ (Ask g) d₁ H₁ O U ∧
      AgreesBefore t₀ d₁ P₁ O U := by
  obtain ⟨c,k,rfl,a,s,d,o⟩ := read_offer t
  have y := d.grade t₀
  exact ⟨_,R₀.checked (.inl (m.lower R₀.ordinal s)) a y,
    .inr ⟨u,c,s,y,fun _ l => P.label_mem w l⟩,(fulfills_iff f v).mp o⟩

theorem preCut (m : UpTo x z) (a : Admits x)
    (w : Grade t₀ (Ask g) 3 P₁ x O) (f : fit 𝔸 d₁ P₁ H₁ P₂) (u : ¬post 𝔸 d₁)
    (J : Shift (engine W t₀) g (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b (cutBase t₀ d₁ O))
    (k : Admits y) (l : mem y b) (t : Grade t₀ (Ask g) 3 H₁ y O')
    (r : MapsAhead t₀ (Ask g) d₁ P₁ O O' (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O) q b) :
    ∃ V, Grade t₀ (Ask g) 3 P₂ x V ∧ Kept t₀ d₁ P₁ O V := by
  have d := R₀.ranked m a w
  have z' := m.trans R₀.ordinal (d.upto (w.ends d.1) (fitCut 𝔸 f).1)
  obtain ⟨h,j,s,i,o⟩ := mapQuery J f (R₀.reach m) w.storable
    (Scope.down J.right.here l) t.storable r
  obtain ⟨_,v⟩ := offer_grade k l t o
  obtain ⟨p,e,g'⟩ := J.symm.supply (Along.symm s) v
  obtain ⟨U,L,c,b'⟩ := R₀.readPre f u J.left z' i e g'
  obtain ⟨V,B,n,_⟩ := R₀.splice m a w f L c b'
  exact ⟨V,B,n⟩
end Room

#print axioms Room.preCut
end GapStudy.ThreeSort.Local.Obj.BLBMS
