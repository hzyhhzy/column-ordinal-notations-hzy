import Interval.Address
/-! Recover the transformed path, root column and root tail at every valid address. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


theorem pick_right (v : X[c]?=some Q) :
    (A++X.map (row w m))[c+A.length]?=some (row w m Q) := by
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel,List.getElem?_map,v];rfl

theorem raise_entry (h : Q[i]?=some (p,H)) :
    (row w m Q)[i]?=some (p+m,raiseF w m H) := by
  rw [row_ne (by rintro rfl;simp at h),raise_row_map,List.getElem?_map,h];rfl

theorem raise_forest (v : E.forestAt π=some F) :
    (raiseF w m E).forestAt π=some (raiseF w m F) := by
  induction π generalizing E with
  | nil => simp [Tree.forestAt] at v;subst F;rfl
  | cons z π ih =>
    obtain ⟨c,i⟩ := z
    rw [Tree.forestAt_cons] at v ⊢
    obtain ⟨⟨p,H⟩,q,r⟩ := Option.bind_eq_some_iff.mp v
    obtain ⟨Q,g,h⟩ := Option.bind_eq_some_iff.mp q
    rw [raiseF_cols,List.getElem?_map,g]
    simp only [Option.map_some,Option.bind_some,raise_entry h]
    exact ih r

theorem glue_forest (v : E.forestAt π=some F) :
    ∃ G Y, (glue w A E).forestAt (movePath A.length π)=some G ∧
      G.cols=Y++F.cols.map (row w A.length) ∧ Y.length=inc A.length π := by
  cases π with
  | nil =>
    simp [Tree.forestAt] at v;subst F
    exact ⟨_,A,rfl,glue_cols,rfl⟩
  | cons z π =>
    obtain ⟨c,i⟩ := z
    rw [Tree.forestAt_cons] at v
    obtain ⟨⟨p,H⟩,q,r⟩ := Option.bind_eq_some_iff.mp v
    obtain ⟨Q,g,h⟩ := Option.bind_eq_some_iff.mp q
    refine ⟨raiseF w A.length F,[],?_,raiseF_cols,rfl⟩
    rw [movePath,Tree.forestAt_cons,glue_cols,pick_right g]
    simp only [Option.bind_some,raise_entry h]
    exact raise_forest r

theorem glue_col (v : E.colAt C=some Q) :
    (glue w A E).colAt (move A.length C)=some (row w A.length Q) := by
  obtain ⟨F,f,g⟩ := Option.bind_eq_some_iff.mp v
  obtain ⟨G,Y,u,k,d⟩ := glue_forest (w:=w) (A:=A) f
  simp only [Tree.colAt,move,u,Option.bind_some,k,←d]
  exact pick_right g

theorem tail_move (v : E.forestAt C.path=some F) :
    (((glue w A E).forestAt (move A.length C).path).getD Tree.empty).cols.drop
      ((move A.length C).col+1) = (F.cols.drop (C.col+1)).map (row w A.length) := by
  obtain ⟨G,Y,u,k,d⟩ := glue_forest (w:=w) (A:=A) v
  simp only [move,u,Option.getD_some,k,←d]
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega : Y.length≤C.col+Y.length+1),List.nil_append,show C.col+Y.length+1-Y.length=C.col+1 by omega,
    ←List.map_drop]
#print axioms glue_col

end BLBMS.Interval
