import Bound.Adjoin
import Bound.Matched
/-! The finite query at a cut uses the indices of the receiving frame. -/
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


def Ahead (A : World) (d p i : A.N) :=
  live A p i ∧ precedes A p i (slotE A (pivot A d))

def Required (t : History.TrueArithmetic M) (d p : M.N) (O : M.N → Obj D)
    (i : M.N) (x : Obj D) :=
  ∃ e, Ahead (world D t) d p e ∧ push (world D t) d e=i ∧ O e=x

theorem Ahead.keep {A : World} {d p s q i : A.N}
    (l : Ahead A d p i) (f : fit A d p s q) :
    stays A d p (vertex A i) ∧ live A s (push A d i) :=
  partEarlier A f l.1 l.2

theorem Ahead.same {A : World} {d p s q i j : A.N} (l : Ahead A d p i)
    (r : Ahead A d p j) (f : fit A d p s q) (u : push A d i=push A d j) : i=j :=
  pushInj f l.1 (l.keep f).1 r.1 (r.keep f).1 u

omit [OrderedBasis D] in
theorem required_fn (f : fit 𝔸 d₁ P₁ H₁ P₂) (O : M.N → Obj D) :
    PartialFn (Required t₀ d₁ P₁ O) := by
  rintro _ _ _ ⟨e,l,rfl,rfl⟩ ⟨i,h,w,rfl⟩
  exact congrArg O (l.same h f w.symm)

omit [OrderedBasis D] in
theorem required_eq (w : ∀ e, Ahead 𝔸 d₁ P₁ e → O e=O' e) :
    Required t₀ d₁ P₁ O=Required t₀ d₁ P₁ O' := by
  funext i y
  apply propext
  constructor
  · rintro ⟨e,l,rfl,rfl⟩; exact ⟨e,l,rfl,(w _ l).symm⟩
  rintro ⟨e,l,rfl,rfl⟩; exact ⟨e,l,rfl,w _ l⟩

omit [OrderedBasis D] in
theorem required_keys (f : fit 𝔸 d₁ P₁ H₁ P₂) (O : M.N → Obj D) :
    BoundedKeys (Required t₀ d₁ P₁ O) := by
  obtain ⟨n,h⟩ := key_bound 𝔸 (fitOk 𝔸 f).2.1
  refine ⟨n,?_⟩
  rintro i y ⟨e,l,rfl,_⟩
  exact h _ (l.keep f).2

omit [OrderedBasis D] in
theorem required_dom (d p : M.N) (O V : M.N → Obj D) (i : M.N) :
    (∃ x, Required t₀ d p O i x) ↔ ∃ y, Required t₀ d p V i y := by
  constructor <;> rintro ⟨_,e,u,rfl,_⟩ <;> exact ⟨_,e,u,rfl,rfl⟩

theorem fulfills_iff (f : fit 𝔸 d₁ P₁ H₁ P₂) (v : Exact k (Required t₀ d₁ P₁ O)) :
    Fulfills t₀ H₁ k O' ↔ AgreesBefore t₀ d₁ P₁ O O' := by
  constructor
  · intro h e l u
    exact (h.at_key ((v _ _).mpr ⟨e,⟨l,u⟩,rfl,rfl⟩)).2.symm
  intro h i y _ w
  obtain ⟨e,l,rfl,rfl⟩ := (v _ _).mp w
  exact ⟨(l.keep f).2,(h e l.1 l.2).symm⟩

theorem fulfills_target (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (v : Exact k (Required t₀ d₁ P₁ (fun e => O' (push 𝔸 d₁ e)))) :
    Fulfills t₀ H₁ k O' :=
  (fulfills_iff f v).mpr fun _ _ _ => rfl

#print axioms fulfills_iff
#print axioms required_fn
end GapStudy.ThreeSort.Local.Obj.BLBMS
