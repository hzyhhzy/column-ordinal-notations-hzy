import Bound.Primitives
/-! Unary inductive closures admit a first-order description by
finite tables. The order used to justify each step is written in
the evidence itself, independently of the sizes of its entries. -/
namespace BLBMS.Logic
open GapStudy.ThreeSort.Local.Arith
open Encodable
open scoped Classical
noncomputable section
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {P Q : X → Prop} {U : X → Y → Prop} {f g : X → Y} {Γ : Context}

set_option maxHeartbeats 1000000

set_option linter.dupNamespace false
set_option autoImplicit false


inductive Walk (S : X → Prop) (N : X → X → Prop) : X → Prop
  | begin {x} (p : S x) : Walk S N x
  | more {x y} (p : Walk S N x) (q : N x y) : Walk S N y

def Certified (S : X → Prop) (N : X → X → Prop) (x : X) :=
  ∃ (T : List (ℕ × X)) (j : ℕ), (j,x) ∈ T ∧
    ∀ (i : ℕ) (y : X), (i,y) ∈ T → S y ∨ ∃ k z, k < i ∧ (k,z) ∈ T ∧ N z y

omit [Primcodable X] in
theorem walk_iff {S : X → Prop} {N : X → X → Prop} {x : X} :
    Walk S N x ↔ Certified S N x := by
  constructor
  · intro h
    induction h with
    | @begin x g =>
      refine ⟨[(0,x)],0,List.mem_singleton_self _,?_⟩
      intro i y m
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact .inl g
    | @more x y _ r ih =>
      obtain ⟨T,j,e,f⟩ := ih
      refine ⟨(j+1,y)::T,j+1,.head _,?_⟩
      intro i z m
      rcases List.mem_cons.mp m with s|s
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj s
        exact .inr ⟨j,x,Nat.lt_succ_self _,.tail _ e,r⟩
      exact (f i z s).imp_right fun ⟨k,u,l,t,q⟩ => ⟨k,u,l,.tail _ t,q⟩
  rintro ⟨T,j,e,f⟩
  induction j using Nat.strong_induction_on generalizing x with
  | h j ih =>
    rcases f _ _ e with s|⟨k,z,l,t,q⟩
    · exact .begin s
    exact .more (ih _ l t) q


end
end BLBMS.Logic
