import Bound.Digits
/-! Readings of the natural-number terms used to state the finite
geometry. There is no requirement that the model be standard. -/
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


abbrev world (D : Basis M) (t : History.TrueArithmetic M) := Arith.model D.B.ar.raw t

namespace NRead
theorem graph (d : Numerical W) {f : M.N → M.N}
    (h : ∃ R, LocalRelation W R ∧ ∀ i j, R (natObj D i) (natObj D j) ↔ f i=j)
    (m : NRead W τ ξ) : NRead W τ (fun x => f (ξ x)) := by
  intro Y υ π e σ l
  have s := NRead.rel d (Q:=fun i j => f i=j) h (m.pull e) (NRead.number d l)
  refine ((l.here d).and s).congr fun y => ⟨?_,?_⟩
  · rintro ⟨r,t⟩
    exact (getNat_spec r).trans (congrArg _ t.symm)
  intro q
  rw [q,getNat_nat]
  exact ⟨nat_mem _ _,rfl⟩

theorem program (d : Numerical W) (m : NRead W τ ξ) (v : NRead W τ η) (i : ℕ) :
    Testable W τ (fun x => M.pred i (ξ x) (η x)) :=
  NRead.rel d (program_index d _) m v

theorem arrow (d : Numerical W) {f : Arith.Arrow} (e : Arith.DefArrow f)
    (m : NRead W τ ξ) : NRead W τ (fun x => f (world D t₀) (ξ x)) :=
  NRead.graph d (Arith.DefRelation.set (F:=fun A i j => f A i=j)
    (fun _ _ _ p q => (e p).eq q) d t₀) m

theorem binary (d : Numerical W) {f : Arith.Binary} (e : Arith.DefBinary f)
    (m : NRead W τ ξ) (v : NRead W τ η) :
    NRead W τ (fun x => f (world D t₀) (ξ x) (η x)) := by
  have j := NRead.arrow (t₀:=t₀) d (f:=fun A i => f A (A.raw.left i) (A.raw.right i))
    (fun _ _ l => e l.left l.right) (NRead.pair d m v)
  simpa only [world,Arith.model,D.B.ar.raw.left_pair,D.B.ar.raw.right_pair] using j

theorem comp (d : Numerical W) {f : ℕ → ℕ} {h : Computable f}
    (m : NRead W τ ξ) : NRead W τ (fun x => Arith.lift h (world D t₀) (ξ x)) :=
  NRead.arrow d (Arith.lift_def h) m

theorem comp₂ (d : Numerical W) {f : ℕ → ℕ → ℕ} {h : Computable₂ f}
    (m : NRead W τ ξ) (v : NRead W τ η) :
    NRead W τ (fun x => Arith.lift₂ h (world D t₀) (ξ x) (η x)) :=
  NRead.binary d (Arith.lift₂_def h) m v

theorem relation (d : Numerical W) {f : Arith.Relation} (e : Arith.DefRelation f)
    (m : NRead W τ ξ) (v : NRead W τ η) :
    Testable W τ (fun x => f (world D t₀) (ξ x) (η x)) :=
  NRead.rel d (e.set d t₀) m v

theorem entry (d : Numerical W) (l : Refers W τ u) (m : NRead W τ ξ) (v : Refers W τ w) :
    Testable W τ (fun x => At (u x) (natObj D (ξ x)) (w x)) :=
  m.bind d (R:=fun x i => At (u x) i (w x)) (l.fst.entry (Refers.snd W _) v.fst)

theorem member (d : Numerical W) (m : NRead W τ ξ) (v : Refers W τ u) :
    Testable W τ (fun x => mem (natObj D (ξ x)) (u x)) :=
  m.bind d (R:=fun x i => mem i (u x)) ((Refers.snd W _).mem v.fst)

theorem shared (d : Numerical W) (v : Refers W τ u) (m : NRead W τ ξ) (l : Refers W τ w) :
    Testable W τ (fun x => u x=Obj.pair (natObj D (ξ x)) (w x)) :=
  m.bind d (R:=fun x i => u x=Obj.pair i (w x)) (v.fst.pair (Refers.snd W _) l.fst)
end NRead

macro "num_step" : tactic => `(tactic|
  first
    | assumption
    | refine NRead.unbind (fun _ => by with_reducible rfl) ?_
    | with_reducible apply NRead.number (by assumption)
    | with_reducible apply NRead.comp₂ (by assumption)
    | with_reducible apply NRead.comp (by assumption)
    | apply NRead.pair (by assumption)
    | exact NRead.const (by assumption) _
    | apply NRead.is
    | apply NRead.member (by assumption)
    | apply NRead.entry (by assumption)
    | apply NRead.shared (by assumption)
    | apply NRead.eq (by assumption)
    | apply NRead.program (by assumption)
    | apply Testable.exN (by assumption)
    | apply Testable.allN (by assumption)
    | calc_step)

example (d : Numerical W) (l : Refers W τ u) (v : Refers W τ w) (t : History.TrueArithmetic M) :
    Testable W τ (fun x => ∀ i : M.N, ∃ j : M.N, M.pred lessIndex i j ∧
      At (u x) (natObj D (Arith.addition (world D t) i j)) (w x)) := by
  repeat' num_step

#print axioms NRead.binary
end GapStudy.ThreeSort.Local.Obj.BLBMS
