import Interval.Lookup
import Interval.Stop
import Interval.Replace
/-! The special expansion, including the extra copy when its prefix vanishes. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


theorem move_owner {e : EntryAddr} (h : e.heightPath=sd.col.path) :
    (moved w m sd).ownerEntry=some ⟨move m e.col,e.idx⟩ := by
  obtain ⟨c,i⟩ := e
  simp only [StopData.ownerEntry,moved,move,←h,EntryAddr.heightPath,move_snoc]
  simp

def copies (Q : Column) (p : Nat) (H : Forest) (n : Nat) : Column :=
  Q++List.replicate (n+if Q.isEmpty then 1 else 0) (p,.node H.cols.dropLast)

theorem copies_move :
    copies (raiseRow w m Q) (p+m) (raiseF w m H) n=row w m (copies Q p H n) := by
  have u : copies Q p H n≠[] := by
    cases Q <;> simp [copies]
  rw [row_ne u]
  simp [copies,raise_row_map,raiseF_cols,raise_node,List.map_dropLast]

theorem move_special (h : E≠Tree.empty) (v : stepKind E=some .special) (n : Nat) :
    paperOp (glue w A E) n=(paperOp E n).map (glue w A) := by
  obtain ⟨sd,u,l⟩ := (stepKind_special_iff E).mp v
  obtain ⟨e,o⟩ := Option.isSome_iff_exists.mp (ownerEntry_of_special v u)
  obtain ⟨_,e1,_,Q,p,H,j,r,_⟩ := ownerEntry_spec v u o
  have d := move_stop (w:=w) (A:=A) u
  have t := (stepKind_special_iff _).mpr ⟨_,d,by rw [move_test (stopData_spec u).2.1,l]⟩
  have c := glue_col (w:=w) (A:=A) j
  have k : row w A.length Q=raiseRow w A.length Q.dropLast++[(p+A.length,raiseF w A.length H)] := by
    conv => lhs;rw [←List.dropLast_append_getLast? _ r,row_snoc]
  rw [k] at c
  rw [paperOp_special v u o j r,paperOp_special (p:=p+A.length) (Fl:=raiseF w A.length H) t d (move_owner e1) c (by simp)]
  simp only [List.dropLast_concat,Option.map_some,Option.some.injEq,Hole.fill]
  change replaceAt 0 0 (.node [copies (raiseRow w A.length Q.dropLast) (p+A.length)
    (raiseF w A.length H) n]) (sd.depth-1) (glue w A E)=
    glue w A (replaceAt 0 0 (.node [copies Q.dropLast p H n]) (sd.depth-1) E)
  rw [copies_move,←glue_replace h]
  rfl
#print axioms move_special

end BLBMS.Interval
