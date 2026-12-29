import Bound.Expand
/-! The hidden reading of a qualified frame is qualified at its own last label. -/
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


def Projection (t : History.TrueArithmetic M) (Δ : Oracle D) (b c : Obj D)
    (q : M.N) (k : Obj D) :=
  ∃ p i, hidden (world D t) p q i ∧ ∃ h, before h b ∧ Registered Δ 3 p b h ∧
    Agrees t q (label t p b h) (label t q c k)

theorem projection_test (d : Numerical W) (s : Platform W τ δ) (r : Refers W τ u)
    (a : Refers W τ v) (l : NRead W τ ξ) (h : Refers W τ w) :
    Testable W τ (fun x => Projection t₀ (δ x) (u x) (v x) (ξ x) (w x)) := by
  unfold Projection
  repeat' first | apply registered_test d | apply agrees_test d | graph_step

theorem projection_local (d : Numerical W) (w : W.has g) (l : W.has b) (m : W.has c) :
    LocalTable W (Projection t₀ (Ask g) b c) := by
  intro X τ u v f k
  exact plain5 (F:=fun g b c i h => Projection t₀ (Ask g) b c (getNat i) h)
    (fun g b c i k => projection_test d (.full g) b c (.number d i) k)
    (.const w) (.const l) (.const m) f k

theorem projection_of (w : Grade t₀ Δ 3 P₁ b O) (o : hidden 𝔸 P₁ P₂ i₁)
    (v : Agrees t₀ P₂ O (label t₀ P₂ c k)) : Projection t₀ Δ b c P₂ k := by
  obtain ⟨h,m,r,l⟩ := w
  exact ⟨P₁,i₁,o,h,m,r,(l.symm.restrict (hideRead 𝔸 o).1).trans v⟩

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem hide (m : UpTo b z) (a : Admits b) (w : Grade t₀ (Ask g) 3 P₁ b O)
    (o : hidden 𝔸 P₁ P₂ i₁) :
    Grade t₀ (Ask g) 3 P₂ (atLabel t₀ O i₁) O := by
  obtain ⟨s,l,_⟩ := hideRead 𝔸 o
  have t := R₀.checked m a w
  have r := t.restrict s
  have e := r.ends l
  have d := r.1.endAdmit e
  have v := m.trans R₀.ordinal (t.1.upto (w.ends t.1.1)
    (readLive 𝔸 s (last_live 𝔸 _ _ r.1.1 l)))
  obtain ⟨k,y,f⟩ := w.storable.restrict s r.1 e R₀.numbers (R₀.reach m) (R₀.reach v)
  refine ⟨k,y,?_,f⟩
  refine R₀.invariant v d (projection_local R₀.numbers R₀.table (R₀.reach m) (R₀.reach v))
    ?_ ?_ y (projection_of w o f)
  · rintro j h _ ⟨p,i,u,x,_,q,h'⟩
    exact ((R₀.full m a (q.grade t₀)).hide u).congr h'
  rintro j h j' h' _ k' ⟨p,i,u,x,_,q,hx⟩ B
  obtain ⟨p',i',V,o',w',t'⟩ := R₀.expand m v a (q.grade t₀) u
    (B.congr hx.symm (.refl _ _ _)) ⟨h',k',.refl _ _ _⟩
  exact projection_of w' o' t'

end Room

#print axioms Room.hide
end GapStudy.ThreeSort.Local.Obj.BLBMS
