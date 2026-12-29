import Interval.Heads
import Interval.Root
/-! Ordinary steps and their reverse iteration commute with the translated tail. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


variable {rd' : RootData}

theorem translated_tail (b : 0<m) :
    (replaceAt (r+m) s (raiseF w m Z) k (.node (X.map (row w m)))).cols =
      (replaceAt r s Z k (.node X)).cols.map (row w m) := by
  rw [←rcols_map,←raise_node,slide_replace b,raiseF_cols]

theorem translated_step (b : 0<m) (h : Matched w m rd rd' F G) :
    ordStep (moved w m sd) rd' G (suffix w m sd.Q U) k (raiseF w m Z)=
      raiseF w m (ordStep sd rd F U k Z) := by
  simp only [ordStep,moved,Nat.add_sub_add_right,h.owner,h.level,Hole.fill]
  split
  · exact congrArg (fun v : Column => (Tree.node [v] : Forest))
      (mapped_lastBlock (r:=sd.r) (t:=(k-1)*(sd.t-sd.r)) (s:=k*(sd.t-sd.r)) (Q:=sd.Q)
        (U:=U) (k:=sd.depth-rd.layer-1) (Z:=Z) (w:=w) b)
  rw [h.body,translated_tail b,raise_node,rcols_cons,rcols_map]
  congr 2
  exact mapped_block b

theorem translated_loop (b : 0<m) (h : Matched w m rd rd' F G) (n : Nat) :
    ordLoop (ordStep (moved w m sd) rd' G (suffix w m sd.Q U)) n (raiseF w m Z) =
      raiseF w m (ordLoop (ordStep sd rd F U) n Z) := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih => rw [ordLoop,ordLoop,translated_step b h,ih]

theorem translated_output (b : 0<A.length)
    (h : Matched w A.length rd rd' (source E rd) (source (glue w A E) rd'))
    (l : rest (glue w A E) rd'=suffix w A.length sd.Q (rest E rd)) (n : Nat) :
    ordZ (glue w A E) (moved w A.length sd) rd' n=raiseF w A.length (ordZ E sd rd n) := by
  change ordLoop (ordStep _ _ _ (rest _ _)) _ _=_
  rw [l]
  exact translated_loop (Z:=Tree.empty) b h n
#print axioms translated_output

end BLBMS.Interval
