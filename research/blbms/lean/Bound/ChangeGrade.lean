import Bound.RebaseStep
/-! Transport a qualification, without requiring its original table to lie below the new endpoint. -/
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


omit [OrderedBasis D] in
theorem Agrees.prior (w : Agrees t₀ P₁ O O') : PriorValues t₀ P₁ O O' :=
  fun i m _ => w i m

theorem Storable.congr (h : Storable t₀ P₁ a O) (l : Agrees t₀ P₁ O O') :
    Storable t₀ P₁ a O' := by
  obtain ⟨k,m,w⟩ := h
  exact ⟨k,m,l.symm.trans w⟩

theorem Storable.change (s : Storable t₀ P₁ a O)
    (r : Ranked t₀ P₁ O) (t : Ranked t₀ P₁ O') (e : EndsAt t₀ P₁ O' b)
    (p : PriorValues t₀ P₁ O O') (d : Numerical W) (l : W.has a) (k : W.has b) :
    Storable t₀ P₁ b O' := by
  obtain ⟨h,w,q⟩ := s
  have u := p.symm.trans (q.prior.trans ((r.congr q).prior b))
  have v := u.agrees r.1 e (label_end _ _ _ _)
  exact ((t.congr v).save (label_end _ _ _ _) d k
    (label_local d k (Scope.lower l w) P₁)).congr v.symm

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem changeGrade (u : UpTo a z) (v : UpTo b z) (l : Admits a) (m : Admits b)
    (e : n=1 ∨ n=3) (f : n=3 → Restore t₀ (Ask g) b a)
    (w : ChoiceTip 𝔸 n P₁ i₁) (r : Grade t₀ (Ask g) 3 P₁ a O)
    (T : EndsAt t₀ P₁ O' b) (V : PriorValues t₀ P₁ O O')
    (S : SameValues (Ask g) (baseLabel t₀ O (tip 𝔸 P₁)) a (Ask g) b) :
    Grade t₀ (Ask g) n P₁ b O' := by
  have N : 0 < n := by rcases e with rfl|rfl <;> decide
  have A := R₀.checked u l r
  have L := r.ends A.1.1
  have C : Change t₀ (Ask g) P₁ O O' a b := ⟨⟨_,w.head⟩,L,T,V,m,S⟩
  have B := C.ranked A
  obtain ⟨h,k,y⟩ := r.storable.change A.1 B T V R₀.numbers (R₀.reach u) (R₀.reach v)
  have U := (V.trans (y.prior.trans ((B.congr y).prior a))).agrees A.1.1 L (label_end _ _ _ _)
  refine ⟨h,k,?_,y⟩
  refine R₀.coinduct v m e (rebase_local R₀.numbers R₀.table (R₀.reach u) (R₀.reach v) n)
    ?_ (fun i f' j k _ w r s => R₀.rebaseStep u v l m e f w r s) k ⟨⟨_,w⟩,r.congr U,?_⟩
  · intro i k _ p
    obtain ⟨j,W⟩ := p.1
    have d := R₀.full u l p.2.1
    exact ⟨W.head.enough d.1.1.1 N,(p.change d.1.1 m).valid d⟩
  rw [←U.prior.head A.1.1 w.head]
  exact S
end Room

#print axioms Room.changeGrade
end GapStudy.ThreeSort.Local.Obj.BLBMS
