import Bound.Express
import BLBMS.StarTrial
import Mathlib.Tactic.MkIffOfInductiveProp

/-! A head-symbol based tactic for statements about codes. All the
rules it uses are ordinary Lean theorems. -/
namespace BLBMS.Logic
open GapStudy.ThreeSort.Local.Arith
open Encodable
open scoped Classical
noncomputable section
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {P Q : X → Prop} {U : X → Y → Prop} {f g : X → Y} {Γ : Context}


theorem Present.ne (u : Primrec f) (v : Primrec g) : Present (fun x => f x ≠ g x) :=
  (equal u v).neg

theorem Present.lt {f g : X → ℕ} (u : Primrec f) (v : Primrec g) :
    Present (fun x => f x < g x) := pr (Primrec.nat_lt.comp u v)

theorem Present.le {f g : X → ℕ} (u : Primrec f) (v : Primrec g) :
    Present (fun x => f x ≤ g x) := pr (Primrec.nat_le.comp u v)

theorem Present.mem {g : X → List Y} (u : Primrec f) (v : Primrec g) :
    Present (fun x => f x ∈ g x) := by
  refine Present.iff (Present.some (U:=fun x i => (g x)[i]? = Option.some (f x)) ?_)
    fun _ => List.mem_iff_getElem?.symm
  exact equal (Primrec.list_getElem?.comp (v.comp Primrec.fst) Primrec.snd)
    (Primrec.option_some.comp (u.comp Primrec.fst))

theorem Present.by_cases {S : DecidablePred P} (p : Present P) (q : Present Q)
    {T : X → Prop} (r : Present T) :
    Present (fun x => @ite Prop (P x) (S x) (Q x) (T x)) :=
  ((p.implies q).both (p.neg.implies r)).iff fun x => by split <;> simp [*]

section
open Lean Meta Elab Tactic

private theorem identity_rule : Primrec (fun x : X => x) := Primrec.id

private def logicRule (e : Expr) : Name :=
  if e.isForall then
    if e.bindingBody!.hasLooseBVar 0 then ``Present.every else ``Present.implies
  else match e.getAppFn.constName? with
  | some ``Eq => ``Present.equal
  | some ``Ne => ``Present.ne
  | some ``LT.lt => ``Present.lt
  | some ``LE.le => ``Present.le
  | some ``Membership.mem => ``Present.mem
  | some ``And => ``Present.both
  | some ``Or => ``Present.either
  | some ``Iff => ``Present.equiv
  | some ``Not => ``Present.neg
  | some ``Exists => ``Present.some
  | some ``ite => ``Present.by_cases
  | some n => `BLBMS.Logic.Rule ++ n
  | none => .anonymous

private def termRule (e : Expr) : Name :=
  match e.getAppFn.constName? with
  | some ``Prod.mk => ``Primrec.pair
  | some n => `BLBMS.Logic.Rule ++ n
  | none => .anonymous

private def codeStep (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let p := t.isAppOf ``Present
  unless p || t.isAppOf ``Primrec do throwError "expected Present or Primrec"
  let f := t.appArg!
  let b := ((mkApp f (.bvar 0)).headBeta).consumeMData
  let n := if p then logicRule b else if !b.hasLooseBVars then ``Primrec.const
    else if b.isBVar then ``identity_rule else termRule b
  if (← getEnv).contains n then
    withReducible <| g.apply (← mkConstWithFreshMVarLevels n)
  else
    try
      withReducible g.assumption
      return []
    catch _ => pure ()
    if b.getAppFn.isFVar && b.isApp && !p then
      let u := b.getAppFn
      let h ← mkAppOptM ``Primrec.comp #[some t.getAppArgs[0]!,none,none,
        some t.getAppArgs[2]!,none,none,some u]
      return ← withReducible <| g.apply h
    throwError "no code rule for {n} on {f}"

elab "code_step" : tactic => liftMetaTactic codeStep

end

macro "express" : tactic => `(tactic| repeat' code_step)

end
end BLBMS.Logic
