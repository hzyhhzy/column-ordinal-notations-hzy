import Bound.Labels
/-! Factor one occurrence of a label, using its bounded graph.
This avoids repeating a separate existential and uniqueness test
for every argument of an arc. -/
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


section
open Lean Elab Tactic Meta
private def bindLabel (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOf ``Testable do throwError "expected a test"
  let args := t.getAppArgs
  let h ← withLocalDeclD `x args[3]! fun x => do
    let body := (mkApp args[6]! x).headBeta
    let some v := body.find? (fun j => j.isAppOfArity ``label 8 && !j.hasLooseBVars)
      | throwError "no free label"
    let ty ← inferType v
    let b ← withLocalDeclD `v ty fun w => do
      mkLambdaFVars #[x,w] (body.replace fun e => if e == v then some w else none)
    let vs := v.getAppArgs
    let u ← mkLambdaFVars #[x] vs[5]!
    let w ← mkLambdaFVars #[x] vs[6]!
    let i ← mkLambdaFVars #[x] vs[4]!
    let j ← mkLambdaFVars #[x] vs[7]!
    return mkAppN (mkConst ``use_label) #[args[0]!,args[1]!,args[2]!,args[3]!,u,w,i,j,
      vs[3]!,args[4]!,args[5]!,b]

  withReducible <| g.apply h

elab "label_step" : tactic => liftMetaTactic bindLabel
end




example (d : Numerical W) (l : NRead W τ ξ)
    (r : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Admits (label t₀ (ξ x) (u x) (v x) (ξ x))) := by
  label_step
  all_goals repeat' graph_step

macro "val_step" : tactic => `(tactic| first
  | label_step
  | graph_step)

example (d : Numerical W) (l : NRead W τ ξ)
    (r : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => ∀ i, live (world D t₀) (ξ x) i →
      Admits (label t₀ (ξ x) (u x) (v x) i) ∧
      ∀ j, precedes (world D t₀) (ξ x) j i →
        mem (label t₀ (ξ x) (u x) (v x) j) (label t₀ (ξ x) (u x) (v x) i)) := by
  repeat' val_step

end GapStudy.ThreeSort.Local.Obj.BLBMS
