import Compare.Strict
import Bound.Placement
import R5WEquality
import YNext.WeakBounds

/-! Combine the strict embedding with the weak ω-Y initial segment and both independent iBLP estimates. -/
namespace BLBMS.Comparison
set_option autoImplicit false
noncomputable section

open IBLP IBLP.Shift IBLP.WF030

def address := fromLimit 0 [3,0,1,1,1]

theorem addressPath : IBLP.Path D address := by
  change IBLP.Path D (ones 3)
  rw [J_eq]
  exact J_path

/-- The cut is the actual standard expression reached by indices 3,2,1,1. -/
def marker : BTBMS.Std := R4Validity.read WeakE.stack

theorem marker_path : ((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
    (fun x => BTBMS.expand x 1) = some marker.val := R5WEquality.expand3211

theorem omega_eq_cut :
    OmegaY.PTO.omegaType = @Ordinal.typein _ BTBMS.Std.lt bt_wellOrder marker :=
  R5WEquality.endpoint.choose_spec.1

theorem omega_lt_bt : OmegaY.PTO.omegaType < btLimit := by
  letI := bt_wellOrder
  rw [omega_eq_cut]
  exact Ordinal.typein_lt_type _ _

theorem address_lt_bt : R address < btLimit :=
  YNext.Omega.address_upper.trans_lt omega_lt_bt

theorem bounds :
    R (fromLimit 0 [3,0,1,1,1]) ≤ OmegaY.PTO.omegaType ∧
    OmegaY.PTO.omegaType < btLimit ∧ btLimit ≤ shell.value ∧
    shell.value < BLBMS.limit ∧ BLBMS.limit < R (op D 2) :=
  ⟨YNext.Omega.address_upper,omega_lt_bt,bt_le_shell,shell.value_lt_limit,Placement.upper⟩

theorem address_lt_bl : R address < BLBMS.limit := address_lt_bt.trans bt_lt_bl

theorem between_keys {X Y : Diagram} (a : IBLP.Path D X) (b : IBLP.Path D Y) (l : R X<R Y) :
    keys X<keys Y := by
  rcases wellOrder030.tri ⟨X,a⟩ ⟨Y,b⟩ with e|e|e
  · exact e
  · have p : X=Y := congrArg Subtype.val e
    exact (l.ne (congrArg R p)).elim
  exact (l.not_ge (des_lt (sound030.ofPath a) ((sound030.order b a).mpr e)).le).elim

theorem btPointExists : ∃! q : Beneath Placement.row, R q.val = btLimit :=
  (GapStudy.Joint.below_exact Placement.rowPath).mpr (bt_lt_bl.trans Placement.upper)

def btPoint : Diagram := btPointExists.exists.choose.val
theorem btPath : IBLP.Path D btPoint := below_path Placement.rowPath btPointExists.exists.choose
theorem btRank : R btPoint = btLimit := btPointExists.exists.choose_spec

theorem address_chain :
    keys address < keys btPoint ∧ keys btPoint < keys Placement.point ∧
    keys Placement.point < keys Placement.row := by
  exact ⟨between_keys addressPath btPath (by rw [btRank];exact address_lt_bt),
    between_keys btPath Placement.pointPath (by rw [btRank,Placement.pointRank];exact bt_lt_bl),
    Placement.pointKeys⟩

#print axioms omega_eq_cut
#print axioms bounds
#print axioms address_lt_bl
#print axioms address_chain
end
end BLBMS.Comparison
