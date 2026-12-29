import IBLPShift.Seeds
import Compare.Stitch
/-! A concrete address and a kernel evaluation of its full diagram. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


open IBLP IBLP.Shift IBLP.WF030

def digits : List Nat := [3,0,1,1,2,0,0,0,1,1,1,1,1,1,1,1,1,1,2,0,0,0,1]

def lower := fromLimit 0 digits

theorem lower_path : IBLP.Path IBLP.D lower :=
  below_run (.here IBLP.D) [1,1,2,0,0,0,1,1,1,1,1,1,1,1,1,1,2,0,0,0,1]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem lower_eq : lower=after IBLP.Shift.J++[⟨1,[7,8],[]⟩] := by cbv

#print axioms lower_eq

end BLBMS.Interval
