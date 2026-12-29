import Bound.Matched
import Bound.FiniteKeys
/-! Represent a bounded assignment by a single object below its last value. -/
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


def LocalVal (W : Scope D) (O : M.N → Obj D) :=
  LocalTable W (fun i y => O i=y)

theorem label_eq_test (d : Numerical W) (m : NRead W τ ξ) (l : Refers W τ u)
    (h : Refers W τ v) (n : NRead W τ η) (z : Refers W τ w) :
    Testable W τ (fun i => label t₀ (ξ i) (u i) (v i) (η i) = w i) := by
  repeat' val_step

theorem live_test (d : Numerical W) (m : NRead W τ ξ) (n : NRead W τ η) :
    Testable W τ (fun i => live 𝔸 (ξ i) (η i)) := by
  repeat' graph_step

theorem prior_event_test (d : Numerical W) (m : NRead W τ ξ) (n : NRead W τ η) :
    Testable W τ (fun i => live 𝔸 (ξ i) (η i) ∧ ¬ last 𝔸 (ξ i) (η i)) := by
  repeat' graph_step

theorem label_local (d : Numerical W) (u : W.has b) (v : W.has h) (p : M.N) :
    LocalVal W (label t₀ p b h) := by
  intro X τ i j m n
  exact plain4 (F:=fun b h i y => label t₀ p b h (getNat i)=y)
    (fun f l u j => label_eq_test d (.const d p) f l (.number d u) j) (Mark.const u) (Mark.const v) m n

theorem live_local (d : Numerical W) (p : M.N) (m : Mark W τ u) :
    Plain W τ (fun x => live 𝔸 p (getNat (u x))) :=
  plain1 (F:=fun x => live 𝔸 p (getNat x)) (fun u => live_test d (.const d p) (.number d u)) m

theorem prior_local (d : Numerical W) (p : M.N) (m : Mark W τ u) :
    Plain W τ (fun x => live 𝔸 p (getNat (u x)) ∧ ¬last 𝔸 p (getNat (u x))) :=
  plain1 (F:=fun x => live 𝔸 p (getNat x) ∧ ¬last 𝔸 p (getNat x))
    (fun u => prior_event_test d (.const d p) (.number d u)) m

theorem Ranked.save (r : Ranked t₀ P₁ O) (e : EndsAt t₀ P₁ O b) (d : Numerical W)
    (w : W.has b) (p : LocalVal W O) : Storable t₀ P₁ b O := by
  let S := fun i y => (live 𝔸 P₁ i ∧ ¬last 𝔸 P₁ i) ∧ O i=y
  have u : LocalTable W S := by
    intro X τ i j m n
    exact (prior_local (t₀:=t₀) d P₁ m).and (p m n)
  have f : PartialFn S := fun _ _ _ l m => l.2.symm.trans m.2
  obtain ⟨n,h⟩ := key_bound 𝔸 r.1
  obtain ⟨k,l,g⟩ := make_table d w (r.endAdmit e) u f
    (fun i y t => t.2 ▸ earlier (r.below e t.1.1 t.1.2))
    ⟨n,fun i _ t => h i t.1.1⟩
  refine ⟨k,l,?_⟩
  intro i v
  by_cases t : last 𝔸 P₁ i
  · exact (e _ t).trans (label_last t).symm
  exact (Stored.read (t₀:=t₀) (P₁:=P₁) (e₁:=i)
    (h:=k) (b:=b) (x:=O i) ⟨t,g.lookup f ⟨⟨v,t⟩,rfl⟩⟩).symm

#print axioms Ranked.save
end GapStudy.ThreeSort.Local.Obj.BLBMS
