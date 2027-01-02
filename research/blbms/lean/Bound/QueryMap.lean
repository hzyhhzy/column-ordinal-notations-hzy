import Bound.Constraint
/-! Transport a complete set of interface constraints by one term map. -/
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


theorem source_test (d : Numerical W) (m : NRead W τ ξ) (l : NRead W τ η)
    (a : Refers W τ u) (h : Refers W τ v) (n : NRead W τ ζ) (x : Refers W τ w) :
    Testable W τ (fun i => Required t₀ (ξ i) (η i) (label t₀ (η i) (u i) (v i)) (ζ i) (w i)) := by
  simp only [Required,Ahead]
  repeat' val_step

theorem pushed_test (d : Numerical W) (m : NRead W τ ξ) (l : NRead W τ η)
    (s : NRead W τ ξ₁) (a : Refers W τ u) (h : Refers W τ v)
    (n : NRead W τ ζ) (x : Refers W τ w) :
    Testable W τ (fun i => Required t₀ (ξ i) (η i)
      (fun e => label t₀ (ξ₁ i) (u i) (v i) (push 𝔸 (ξ i) e)) (ζ i) (w i)) := by
  simp only [Required,Ahead]
  repeat' val_step

theorem source_local (d : Numerical W) (m : W.has b) (r : Storable t₀ P₁ b O) (d₁ : M.N) :
    LocalTable W (Required t₀ d₁ P₁ O) := by
  obtain ⟨h,v,a⟩ := r
  rw [required_eq (d₁:=d₁) (O':=label t₀ P₁ b h) (fun i l => a i l.1)]
  intro X τ i j l k
  exact plain4 (F:=fun b h i y => Required t₀ d₁ P₁ (label t₀ P₁ b h) (getNat i) y)
    (fun b h i y => source_test d (.const d d₁) (.const d P₁) b h (.number d i) y)
    (.const m) (.const (Scope.lower m v)) l k

theorem pushed_local (d : Numerical W) (m : W.has b) (r : Storable t₀ H₁ b O)
    (f : fit 𝔸 d₁ P₁ H₁ P₂) :
    LocalTable W (Required t₀ d₁ P₁ (fun e => O (push 𝔸 d₁ e))) := by
  obtain ⟨h,v,a⟩ := r
  rw [required_eq (P₁:=P₁) (d₁:=d₁) (O':=fun e => label t₀ H₁ b h (push 𝔸 d₁ e))
    (fun _ l => a _ (l.keep f).2)]
  intro X τ i j l k
  exact plain4 (F:=fun b h i y => Required t₀ d₁ P₁
    (fun e => label t₀ H₁ b h (push 𝔸 d₁ e)) (getNat i) y)
    (fun b h i y => pushed_test d (.const d d₁) (.const d P₁) (.const d H₁)
      b h (.number d i) y)
    (.const m) (.const (Scope.lower m v)) l k

def MapsAhead (t : History.TrueArithmetic M) (Δ : Oracle D) (d i : M.N) (O U : M.N → Obj D)
    (p a q b : Obj D) := ∀ e, Ahead (world D t) d i e →
  Sends Δ p a q b (O e) (U (push (world D t) d e))

theorem mapQuery (J : Shift (engine W t₀) g p a q b p)
    (f : fit 𝔸 d₁ P₁ H₁ P₂) (v : W.has x) (s : Storable t₀ P₁ x O)
    (w : W.has y) (t : Storable t₀ H₁ y O')
    (z : MapsAhead t₀ (Ask g) d₁ P₁ O O' p a q b) :
    ∃ h k, Maps g p a q b p (board H₁ h) (board H₁ k) ∧
      Exact h (Required t₀ d₁ P₁ O) ∧ Fulfills t₀ H₁ k O' := by
  have d := J.left.numbers
  obtain ⟨h,k,m,i,j⟩ := make_maps J (engine_static _ _) (source_local d v s d₁)
    (pushed_local d w t f) (required_fn f _) (required_fn f _)
    (required_dom _ _ _ _) (required_keys f _) (by
      rintro _ _ _ ⟨e,l,rfl,rfl⟩ ⟨u,r,a,rfl⟩
      obtain rfl := r.same l f a
      exact z _ l)
  exact ⟨h,k,J.pairwise (J.fixed (J.common.lt (nat_mem _ _))) m,i,fulfills_target f j⟩

#print axioms mapQuery
end GapStudy.ThreeSort.Local.Obj.BLBMS
