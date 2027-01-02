import Interval.RowStep
/-! Successive descendants can be read by prepending one copy and moving the previous descendant to the right. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


theorem shift_cols_eq : (shift 0 m E).cols=slide m E.cols := by
  cases E; simp [shift,Tree.map,treeMapCols_eq_map,slide,Tree.cols]

theorem slide_append : slide m (X++Y)=slide m X++slide m Y := List.map_append

theorem next_run (k : Nat) (Z : Forest) :
    run w X (k+2) (shift 0 (X.length+1) Z)=shift 0 (X.length+1) (run w X (k+1) Z) := by
  have v : ∀ F : Forest, F=.node F.cols := by rintro ⟨Y⟩;rfl
  conv => rhs;rw [v (shift 0 (X.length+1) _),shift_cols_eq]
  unfold run
  rw [shift_cols_eq,Tree.cols,slide_append,slide_append,slide_slide,slide_slide]
  rw [show k+2-1=k+1 by omega,Nat.add_sub_cancel,
      show (k+2)*(X.length+1)=(X.length+1)+(k+1)*(X.length+1) by rw [show k+2=k+1+1 by omega,Nat.add_mul,one_mul,add_comm],
      show (k+1)*(X.length+1)=(X.length+1)+k*(X.length+1) by rw [Nat.add_mul,one_mul,add_comm]]

theorem run_succ (n : Nat) (Z : Forest) :
    ordLoop (run w X) (n+1) (shift 0 (X.length+1) Z)=
      .node (pad w::slide (X.length+1) (X++(ordLoop (run w X) n Z).cols)) := by
  induction n generalizing Z with
  | zero =>
    simp only [ordLoop,run,Nat.sub_self,zero_mul,Nat.zero_add,one_mul,slide_zero,shift_cols_eq,slide_append]
    rfl
  | succ n ih =>
    rw [ordLoop,next_run,ih];rfl

def tailBlock (w : Bool) (X : List Column) (n : Nat) :=
  X++(ordLoop (run w X) n Tree.empty).cols

theorem tail_zero : tailBlock w X 0=X := by simp [tailBlock,ordLoop,Tree.empty,Tree.cols]

theorem tail_succ :
    tailBlock w X (n+1)=X++(pad w::slide (X.length+1) (tailBlock w X n)) := by
  have h := run_succ (w:=w) (X:=X) n Tree.empty
  have z : shift 0 (X.length+1) Tree.empty=Tree.empty := rfl
  rw [z] at h
  rw [tailBlock,h];rfl

theorem binder_out (u : IsStd (binder w X)) (n : Nat) :
    BTBMS.expand (binder w X) n=some (start (tailBlock w X n)) := run_out u n
#print axioms tail_succ

end BLBMS.Interval
