import Compare.RootSlot
/-! Run the paper's ordinary loop for a root whose following sibling starts the continuation. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}
open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}
variable {sd : StopData} {rd : RootData}

structure Blueprint (O : Ordinary) (sd : StopData) : Prop extends Ordinary.Base O where
  start : height O.a O.r=sd.r
  finish : height O.a O.t=sd.t
  left : Strip O.proto O.t (O.t+1) O.v sd.Q

theorem copies_side (A : Blueprint O sd) (slot : RootSlot E sd rd G X d)
    (g : Strip O.a O.r O.q (past O.a O.r) (G.drop rd.cursor))
    (T : Ribbon O.a O.t (past O.a O.r) (sd.depth-d) X)
    (j : (cell O.a (past O.a O.r)).depth=(cell O.a O.r).depth) :
    Copies O E sd rd := by
  have m := T.le.trans_lt A.tv
  have P := T.cut A.form.toForm A.prefix A.tv
  have y := A.prefix.key.past_eq m
  rw [y] at P
  have w : (cell O.proto (past O.proto O.r)).depth=(cell O.proto O.r).depth := by
    rw [←y,←A.prefix.key.depth m,←A.prefix.key.depth A.rv,j]
  have e := g.close (A.prefix.keeps A.form.toForm) A.rcol
    (fun _ h _ => (head_within h).nested.trans m.le)
  have b : rd.owner=false := Bool.eq_false_iff.mpr (fun h => T.ne (slot.owned.mp h))
  apply copies_of_step
  intro n k B _ z v
  have q := place_side A.toBase z A.left e P w v
  simp only [ordStep,b,Bool.false_eq_true,if_false,Nat.add_sub_cancel,slot.stage,
    slot.row,slot.next,←A.start,←A.finish]
  exact q

#print axioms copies_side

end ScanRead
end BLBMS
