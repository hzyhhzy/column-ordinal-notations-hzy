import Compare.SideLoop
/-! If the owner expansion is defined, its open last head survives the cursor. Run all copies through that head. -/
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

theorem drop_owner (h : (U++[(p,H)]).drop k≠[]) :
    (U++[(p,H)]).drop k=U.drop k++[(p,H)] := by
  have u : k≤U.length := le_of_not_gt fun t =>
    h (List.drop_eq_nil_of_le (by simp;omega))
  rw [List.drop_append_of_le_length u]

theorem copies_owner (A : Blueprint O sd) (slot : RootSlot E sd rd (U++[(p,.node X)]) [] d)
    (g : Strip O.a O.r O.q x (U.drop rd.cursor))
    (m : x∈heads O.a O.r) (l : O.q≤x) (a1 : (cell O.a x).addr=p)
    (T : Ribbon O.a O.t (x+1) (sd.depth-d-1) X)
    (j : (cell O.a (x+1)).depth=(cell O.a x).depth+1) :
    Copies O E sd rd := by
  have v := T.le.trans_lt A.tv
  have b := (Nat.lt_succ_self x).trans v
  have P := T.cut A.form.toForm A.prefix A.tv
  have w : (cell O.proto (x+1)).depth=(cell O.proto x).depth+1 := by
    rw [←A.prefix.key.depth v,←A.prefix.key.depth b,j]
  have e := g.close (A.prefix.keeps A.form.toForm) A.rcol
    (fun _ h t => (past_earlier_head h m t).trans b.le)
  have f := slot.owned.mpr rfl
  apply copies_of_step
  intro n k B nempty z y
  have ne := nempty f
  rw [slot.row] at ne
  have q := place_owner A.toBase z A.left e ((A.prefix.key.mem b).mp m) l
    ((A.prefix.key.addr b).symm.trans a1) P w y
  simpa [ordStep,f,slot.stage,slot.row,drop_owner ne,←A.start,←A.finish, previous,
    shiftedRow, newRoot, filled, Ordinary.dropAddr,Hole.fill] using q

#print axioms copies_owner

end ScanRead
end BLBMS
