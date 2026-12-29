import Bound.Quantify
import ZThree.Positions
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

theorem Refers.unbind {s : X × Obj D → Obj D}
    (e : ∀ x, s (x.1,omegaObj D) = s x)
    (h : Refers W τ (fun x => s (x,omegaObj D))) : Refers W (extra τ) s :=
  (show (fun x : X × Obj D => s (x.1,omegaObj D)) = s from funext e) ▸ h.fst

macro "bounded_step" : tactic => `(tactic|
  first
    | assumption
    | exact Refers.snd _ _
    | exact Refers.omega (by assumption)
    | exact Refers.nat (by assumption) _
    | refine Refers.unbind (fun _ => rfl) ?_
    | apply Refers.entry
    | apply Refers.pair
    | apply Refers.mem
    | apply Refers.eq
    | apply Refers.before
    | apply Testable.and
    | apply Testable.or
    | apply Testable.neg
    | apply Testable.exMem
    | apply Testable.allMem
    | apply Testable.exPrior
    | apply Testable.allPrior
    | apply Testable.imp
    | apply Testable.iff)

macro "bounded_test" : tactic => `(tactic| repeat' bounded_step)


theorem Refers.transitive (a : Refers W τ u) : Testable W τ (fun x => Trans (u x)) := by
  change Testable W τ (fun x => ∀ y, Obj.mem y (u x) → ∀ z, Obj.mem z y → Obj.mem z (u x))
  bounded_test

theorem Refers.ordinal (a : Refers W τ u) : Testable W τ (fun x => Ordinal (u x)) :=
  a.transitive.and (Testable.allMem (R:=fun _ z => Trans z) a (Refers.snd W τ).transitive)

theorem Refers.limit (a : Refers W τ u) : Testable W τ (fun x => LimitOrdinal (u x)) := by
  have h := Testable.exMem (R:=fun _ z => z=z) a ((Refers.snd W τ).eq (Refers.snd W τ))
  apply a.ordinal.and
  apply Testable.and (h.congr (Q:=fun x => ∃ y, Obj.mem y (u x)) (fun _ => by simp))
  bounded_test

theorem Refers.admits (n : Numerical W) (a : Refers W τ u) :
    Testable W τ (fun x => Admits (u x)) :=
  a.limit.and ((Refers.omega n).mem a)

theorem Refers.here (n : Numerical W) (a : Refers W τ u) :
    Testable W τ (fun x => Here (u x)) := a.mem (Refers.omega n)

example (a : Refers W τ u) (b : Refers W τ v) :
    Testable W τ (fun x => ∀ y, mem y (v x) → ∃ z, before z (u x) ∧
      (At (v x) z y ↔ ∃ i, mem i y ∧ i = pair z (u x))) := by
  bounded_test

#print axioms Refers.admits
end GapStudy.ThreeSort.Local.Obj.BLBMS
