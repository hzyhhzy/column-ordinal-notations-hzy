import Interval.Witness
import Interval.Epsilon
import Compare.Placement
/-! Match the normalization theorem for the 3211 initial segment to the explicit two-column forest. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}

noncomputable section
open Ordinal
open scoped Ordinal
open BLBMS.Comparison
local instance : IsWellOrder BTBMS.Std BTBMS.Std.lt := bt_wellOrder
variable {a b c : Ordinal.{0}}

theorem marker_eq : marker.val=start stem := by
  have a := marker_path
  have b : ((BTBMS.expand (BTBMS.seed 3) 2).bind (fun x => BTBMS.expand x 1)).bind
      (fun x => BTBMS.expand x 1)=some (start stem) := by cbv
  exact Option.some.inj (a.symm.trans b)

theorem omega_height : OmegaY.PTO.omegaType=ht (start stem) := by
  rw [←marker_eq,ht_eq marker.property,omega_eq_cut]
  rfl

theorem small_lower : IBLP.Shift.R address ≤ ht (start stem) := by
  rw [←omega_height];exact YNext.Omega.address_upper

#print axioms small_lower

end

end BLBMS.Interval
