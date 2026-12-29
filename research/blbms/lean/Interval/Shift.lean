import Interval.Prefix
/-! Relocate a whole block. The marker on a previously empty column remains at the fixed origin. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


theorem val_eq : shiftVal (r+m) s (p+m)=shiftVal r s p+m := by
  unfold shiftVal
  split_ifs <;> omega

theorem pad_eq (b : 0<m) :
    Tree.mapCol (shiftVal (r+m) s) (pad w)=pad w := by
  cases w
  · rfl
  simp [pad,zeroHead,Tree.mapCol,Tree.empty,Tree.map,Tree.mapCols,
    shiftVal,show ¬r+m≤0 by omega]

mutual
theorem shift_raise (b : 0<m) (H : Forest) :
    shift (r+m) s (raiseF w m H)=raiseF w m (shift r s H) := by
  match H with
  | .node X =>
    simp only [shift,raise_node,Tree.map,shift_cols b X]
termination_by structural H

theorem shift_cols (b : 0<m) (X : List Column) :
    Tree.mapCols (shiftVal (r+m) s) (raiseCols w m X) =
      raiseCols w m (Tree.mapCols (shiftVal r s) X) := by
  match X with
  | [] => rfl
  | Q::X =>
    rw [rcols_cons,Tree.mapCols,Tree.mapCols,rcols_cons,shift_cols b X]
    congr 1
    have h := shift_row b Q
    cases Q with
    | nil => exact pad_eq b
    | cons z Q => cases z;exact h
termination_by structural X

theorem shift_row (b : 0<m) (Q : Column) :
    Tree.mapCol (shiftVal (r+m) s) (raiseRow w m Q) =
      raiseRow w m (Tree.mapCol (shiftVal r s) Q) := by
  match Q with
  | [] => rfl
  | (p,H)::Q =>
    rw [raise_head,Tree.mapCol,Tree.mapCol,raise_head,val_eq,shift_row b Q]
    have h := shift_raise b H
    unfold shift at h
    rw [h]
termination_by structural Q
end

theorem shift_column (b : 0<m) :
    Tree.mapCol (shiftVal (r+m) s) (row w m Q) =
      row w m (Tree.mapCol (shiftVal r s) Q) := by
  have h := shift_row (r:=r) (s:=s) (w:=w) b Q
  cases Q with
  | nil => exact pad_eq b
  | cons z Q => cases z;exact h

#print axioms shift_raise

end BLBMS.Interval
