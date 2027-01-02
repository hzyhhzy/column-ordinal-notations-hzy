import Bound.GraphTests
import Bound.Vocabulary
import Bound.Chronology
/-! Internal valuations. The last label is a parameter, so the
table for a reading can itself be built below that label. Ambiguous
or missing entries return the parameter as well. Strict increase
will exclude this default at every earlier active event. -/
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


theorem Testable.inst (a : Refers W τ u)
    (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => R x (u x)) := by
  refine ⟨p.plain.comp ((Subst.refl _ _).bind a.mark),?_⟩
  intro A μ s l
  refine (p.demand s (l.up s)).weaken ?_
  intro t _ _ v B f c m x y k
  obtain ⟨q,d⟩ := a.link m k
  have h := v c m (k.bind q)
  rw [d] at h
  exact h

def Stored (t : History.TrueArithmetic M) (p : M.N) (h : Obj D) (e : M.N) (y : Obj D) :=
  ¬last (world D t) p e ∧ Lookup h (natObj D e) y

theorem Stored.unique (m : Stored t₀ P₁ h e₁ x) (n : Stored t₀ P₁ h e₁ y) :
    x=y := m.2.unique n.2

noncomputable def label (t : History.TrueArithmetic M) (p : M.N) (b h : Obj D)
    (e : M.N) : Obj D := by
  classical
  exact if k : ∃ y, Stored t p h e y then k.choose else b

theorem Stored.read (m : Stored t₀ P₁ h e₁ x) :
    label t₀ P₁ b h e₁ = x := by
  unfold label
  split
  · rename_i h
    exact Stored.unique h.choose_spec m
  exact False.elim (by rename_i n; exact n ⟨_,m⟩)

theorem label_cases (t : History.TrueArithmetic M) (p : M.N) (b h : Obj D) (e : M.N) :
    Stored t p h e (label t p b h e) ∨
      ((¬∃ y, Stored t p h e y) ∧ label t p b h e=b) := by
  unfold label
  split
  · rename_i h
    exact .inl h.choose_spec
  exact .inr ⟨by assumption,rfl⟩

theorem label_last (l : last (world D t₀) P₁ e₁) :
    label t₀ P₁ b h e₁ = b :=
  ((label_cases t₀ P₁ b h e₁).resolve_left fun k => k.1 l).2

theorem label_split {R : Obj D → Prop} :
    R (label t₀ P₁ b h e₁) ↔
    (∃ y, before y h ∧ Stored t₀ P₁ h e₁ y ∧ R y) ∨
      ((¬∃ y, before y h ∧ Stored t₀ P₁ h e₁ y) ∧ R b) := by
  constructor
  · intro g
    rcases label_cases t₀ P₁ b h e₁ with d|⟨d,q⟩
    · exact .inl ⟨_,d.2.1.bounds.2,d,g⟩
    exact .inr ⟨fun ⟨_,_,e⟩ => d ⟨_,e⟩,q ▸ g⟩
  rintro (⟨y,_,v,l⟩|⟨n,q⟩)
  · rwa [v.read]
  rw [((label_cases t₀ P₁ b h e₁).resolve_left fun d => n ⟨_,d.2.1.bounds.2,d⟩).2]
  exact q

theorem stored_test (d : Numerical W) (l : NRead W τ ξ) (j : Refers W τ u)
    (m : NRead W τ η) (r : Refers W τ v) :
    Testable W τ (fun x => Stored t₀ (ξ x) (u x) (η x) (v x)) := by
  unfold Stored Lookup
  repeat' graph_step

theorem use_label (W : Scope D) (τ : Input D X) (R : X → Obj D → Prop)
    (d : Numerical W) (l : NRead W τ ξ) (k : Refers W τ u) (j : Refers W τ v)
    (m : NRead W τ η) (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => R x (label t₀ (ξ x) (u x) (v x) (η x))) := by
  have h := stored_test (t₀:=t₀) d l.fst j.fst m.fst (Refers.snd W τ)
  refine ((Testable.exPrior
    (R:=fun x y => Stored t₀ (ξ x) (v x) (η x) y ∧ R x y) j (h.and p)).or
    ((Testable.exPrior (R:=fun x y => Stored t₀ (ξ x) (v x) (η x) y) j h).neg.and
      (Testable.inst (R:=R) k p))).congr ?_
  exact fun _ => label_split.symm

#print axioms use_label
end GapStudy.ThreeSort.Local.Obj.BLBMS
