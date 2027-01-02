import Interval.Shift
/-! Replacement commutes with marking empty columns. This includes a genuinely empty continuation. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


open ScanRead

theorem unshift (r : Nat) (Q : Column) : Tree.mapCol (shiftVal r 0) Q=Q :=
  Scan.mapCol_shiftVal_zero r Q

theorem append_zero (A : List Column) (z : X≠[]) :
    replaceAt 0 0 Z k (.node (A++X)) = .node (A++(replaceAt 0 0 Z k (.node X)).cols) := by
  induction A with
  | nil => rw [List.nil_append];cases replaceAt 0 0 Z k (.node X);rfl
  | cons Q A ih =>
    rw [List.cons_append,stitch_side _ _ _ _ _ (by simp [z]),unshift,ih];rfl

theorem replace_empty (k : Nat) : replaceAt r s Z k Tree.empty=Tree.empty := by
  cases k <;> simp [replaceAt,Tree.empty,mapLast]

theorem replace_pad (k : Nat) :
    replaceAt 0 0 Z (k+1) (.node [pad w])=.node [pad w] := by
  cases w
  · simp [replaceAt,pad,mapLast]
  change replaceAt 0 0 Z (k+1) (.node [[]++[(0,Tree.empty)]])=_
  rw [stitch_inner,replace_empty]
  rfl

theorem raise_replace (k : Nat) (H : Forest) :
    replaceAt 0 0 (raiseF w m Z) k (raiseF w m H)=raiseF w m (replaceAt 0 0 Z k H) := by
  induction k generalizing H with
  | zero =>
    obtain ⟨X⟩ := H
    cases X using List.reverseRecOn with
    | nil => simp [replaceAt,raise_node]
    | append_singleton X Q =>
      rw [raise_node,rcols_map,List.map_append,List.map_singleton,append_zero _ (by simp),
        stitch_stop,append_zero _ (by simp),stitch_stop]
      simp [raiseF_cols,raise_node]
  | succ k ih =>
    obtain ⟨X⟩ := H
    cases X using List.reverseRecOn with
    | nil => simp [replaceAt,raise_node,mapLast]
    | append_singleton X Q =>
      rw [raise_node,rcols_map,List.map_append,List.map_singleton,append_zero _ (by simp),
          append_zero (Z:=Z) X (by simp)]
      cases Q using List.reverseRecOn with
      | nil =>
        rw [row_nil,replace_pad,show replaceAt 0 0 Z (k+1) (.node [[]])=.node [[]] by simp [replaceAt,mapLast]]
        simp [raise_node,Tree.cols]
      | append_singleton Q z _ =>
        obtain ⟨p,F⟩ := z
        rw [row_snoc,stitch_inner,stitch_inner,unshift,unshift,ih]
        simp [raise_node,Tree.cols,shiftVal]

theorem slide_replace (b : 0<m) :
    replaceAt (r+m) s (raiseF w m Z) k (raiseF w m H)=
      raiseF w m (replaceAt r s Z k H) := by
  rw [replaceAt_eq_shift,shift_raise b,raise_replace,←replaceAt_eq_shift]

theorem glue_replace (b : H≠Tree.empty) :
    replaceAt 0 0 (raiseF w A.length Z) k (glue w A H) =
      glue w A (replaceAt 0 0 Z k H) := by
  obtain ⟨X⟩ := H
  rw [glue_node,append_zero _ (by simp;exact fun h => b (by rw [h];rfl))]
  rw [←rcols_map,←raise_node,raise_replace,glue,raiseF_cols,rcols_map]

#print axioms slide_replace

end BLBMS.Interval
