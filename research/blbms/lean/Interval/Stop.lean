import Interval.Address
/-! Preserve the controlling parent, stopping depth and prefix under each of the two translations. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


theorem move_stop_aux (u : stopF π (.node X)=some sd)
    (h : A.length=inc m π) (l : sd.depth<π.length+n) :
    stopF (movePath m π) (.node (A++X.map (row w m)))=some (moved w m sd) := by
  induction n generalizing π X A with
  | zero =>
    obtain ⟨_,_,q,_⟩ := stopF_core _ _ _ u
    omega
  | succ n ih =>
    cases X using List.reverseRecOn with
    | nil => simp [stopF,stopCols] at u
    | append_singleton X Q =>
      cases Q using List.reverseRecOn with
      | nil => simp [stopF,stopCols_snoc,stopCol] at u
      | append_singleton Q z =>
        obtain ⟨p,H⟩ := z
        rw [stopF_snoc] at u
        rw [List.map_append,List.map_singleton,row_snoc,←List.append_assoc,stopF_snoc]
        have a : (A++X.map (row w m)).length=X.length+inc m π := by
          simp [h,Nat.add_comm]
        rw [a]
        by_cases q : H=Tree.empty
        · subst H
          rw [if_pos rfl] at u
          cases u
          rw [raise_empty,if_pos rfl,moved_len,moved]
          have f := move_num (C:=⟨π,X.length⟩) (m:=m)
          rw [←f]
          rfl
        rw [if_neg q] at u
        obtain ⟨L⟩ := H
        have j : L≠[] := fun r => q (r ▸ rfl)
        have a1 : raiseF w m (.node L)≠Tree.empty := by simp [raise_node,Tree.empty,j]
        rw [if_neg a1,raise_length,←move_snoc,raise_node,rcols_map]
        exact ih (A:=[]) u (by simp [inc]) (by simp;omega)

theorem move_stop (u : stopData E=some sd) : stopData (glue w A E)=some (moved w A.length sd) := by
  obtain ⟨X⟩ := E
  rw [glue_node]
  exact move_stop_aux (π:=[]) (X:=X) (n:=sd.depth+1) u rfl (by simp)

#print axioms move_stop

end BLBMS.Interval
