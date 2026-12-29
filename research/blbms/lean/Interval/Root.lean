import Interval.Stop
import Interval.Suffix
/-! Root data under both prefix translations. Only the suffix after the cursor enters the loop. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def rest (E : Forest) (rd : RootData) := ((E.colAt rd.col).getD []).drop rd.cursor

def source (E : Forest) (rd : RootData) := (E.forestAt rd.col.path).getD Tree.empty

structure Matched (w : Bool) (m : Nat) (rd rd' : RootData) (F G : Forest) : Prop where
  level : rd'.layer=rd.layer
  owner : rd'.owner=rd.owner
  body : G.cols.drop (rd'.idx+1)=(F.cols.drop (rd.idx+1)).map (row w m)

theorem move_ordinary (v : stepKind E=some .ordinary) :
    stepKind (glue w A E)=some .ordinary := by
  obtain ⟨sd,C,h,l,g⟩ := (stepKind_ordinary_iff _).mp v
  exact (stepKind_ordinary_iff _).mpr ⟨_,_,move_stop h,by rw [move_test (stopData_spec h).2.1,l],
    move_resolve g⟩

theorem match_root (d : CondI E) (s : stopData E=some sd) (v : rootData E=some rd) :
    ∃ rd', rootData (glue w A E)=some rd' ∧
      Matched w A.length rd rd' (source E rd) (source (glue w A E) rd') ∧
      rest (glue w A E) rd'=suffix w A.length sd.Q (rest E rd) := by
  obtain ⟨a,l,x,_,_,c,y,o⟩ := rootData_spec s v
  obtain ⟨P,h⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp c)
  obtain ⟨F,f,_⟩ := Option.bind_eq_some_iff.mp h
  have i := move_resolve (m:=A.length) a
  have g := move_ordinary (w:=w) (A:=A) (rootData_unpack s v).1
  have j := move_stop (w:=w) (A:=A) s
  let rd' := rootOf (glue w A E) (moved w A.length sd) (move A.length rd.col)
  have e : rootData (glue w A E)=some rd' := by
    rw [rootData_eq_of_stopData j,if_pos g]
    exact congrArg (Option.map (rootOf _ _)) i
  have ce : rd'.col=move A.length rd.col := rfl
  obtain ⟨_,l',x',_,_,_,y',o'⟩ := rootData_spec j e
  refine ⟨rd',e,⟨?_,?_,?_⟩,?_⟩
  · rw [l,l',ce];exact moved_len
  · obtain ⟨G,Y,u,k,z⟩ := glue_forest (w:=w) (A:=A) f
    apply Bool.eq_iff_iff.mpr
    rw [o,o',ce]
    simp [move,u,f,k,←z];omega
  · simp only [source,x,x',ce,f,Option.getD_some]
    exact tail_move f
  simp only [rest,y,y',rootKeys,queryKeys,ce,move_num,h,glue_col h,Option.getD_some,moved]
  exact drop_cursor (pure_col d h) (pure_query d s)
#print axioms match_root

end BLBMS.Interval
