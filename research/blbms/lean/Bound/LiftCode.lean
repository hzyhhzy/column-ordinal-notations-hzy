import Bound.WeldCode
/-! Arithmetic names for first-order tests and operations. A lift
only uses the standard program for its argument or the definability
certificate. No uniform standard bound on arguments is imposed. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {X Y : Type} [Primcodable X] [Primcodable Y]
    {P : X → Prop} {f : X → Y} {Γ : Context} {z : Value Γ}

def readP (p : Present P) := p.atom
def readF (h : Primrec f) := lift (toN_pr h).to_comp

theorem evalP (p : Present P) (x : X) :
    readP p genuine (encode x) ↔ P x := p.std x

theorem evalF (h : Primrec f) (x : X) :
    readF h genuine (encode x) = encode (f x) := by simp [readF]

theorem evalNat {g : X → ℕ} (h : Primrec g) (x : X) :
    readF h genuine (encode x) = g x := by
  rw [evalF]
  rfl

theorem formP {p : Present P} (m : GapStudy.ThreeSort.Local.Arith.Term Γ z) :
    Def Γ (fun A w => readP p A (z A w)) := p.defn m

theorem formF {h : Primrec f} (m : GapStudy.ThreeSort.Local.Arith.Term Γ z) :
    GapStudy.ThreeSort.Local.Arith.Term Γ (fun A w => readF h A (z A w)) :=
  lift_def _ m

register_simp_attr std_graph

section
open Lean Meta Elab Tactic
elab "from_standard " a:ident : tactic => do
  let v ← getFVarId a
  liftMetaTactic fun g => g.withContext do
    let p ← mkLambdaFVars #[.fvar v] (← g.getType)
    g.apply (← mkAppOptM ``GapStudy.ThreeSort.Local.Arith.transfer #[some p])

end

macro "graph_form" : tactic =>
  `(tactic| repeat' first
    | with_reducible exact Def.bottom _
    | with_reducible exact Def.top _
    | with_reducible apply Def.iff
    | with_reducible apply Def.imp
    | with_reducible apply Def.and
    | with_reducible apply Def.or
    | with_reducible apply Term.not_eq
    | with_reducible apply Def.neg
    | with_reducible apply Def.all'
    | with_reducible apply Def.exists'
    | with_reducible apply Term.eq
    | with_reducible apply Term.rel
    | with_reducible apply formP
    | with_reducible apply formF
    | with_reducible apply Term.pair
    | with_reducible apply Term.succ
    | with_reducible exact Term.zero
    | arith_var
    | exact Mark.term ⟨some (some (some (some (some (some (some (some (none)))))))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some (some (some (some (none))))))))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some (some (some (some (some (none)))))))))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some (some (some (some (some (some (none))))))))))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some (some (some (some (some (some (some (none)))))))))))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some (some (some (some (some (some (some (some (none))))))))))))),fun _ _ => rfl⟩
    | exact Mark.term ⟨some (some (some (some (some (some (some (some (some (some (some (some (some (some (none)))))))))))))),fun _ _ => rfl⟩)

macro "model_fact " a:ident : tactic =>
  `(tactic| (from_standard $a; · graph_form))


end
end BLBMS.Numeric
