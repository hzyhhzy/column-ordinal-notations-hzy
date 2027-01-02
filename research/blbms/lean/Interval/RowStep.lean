import Interval.Outer
/-! Reduce an ordinary pass at an outer root to a single explicit column and a translated block. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def slide (a : Nat) (X : List Column) := X.map (Tree.mapCol (shiftVal 0 a))

theorem slide_slide : slide p (slide q X)=slide (p+q) X := by
  have h := shift_add 0 p q (.node X)
  simp only [shift,Tree.map,treeMapCols_eq_map,Tree.node.injEq] at h
  exact h

theorem slide_zero : slide 0 X=X := by simp [slide,shiftVal_zero_fun,treeMapCol_id_fun]

theorem cap_step (k : Nat) (Z : Forest) :
    ordStep (capStop A X Q) (capRoot A) (cap A P X Q) P k Z =
      .node (block A.length ((k-1)*(X.length+1)) (k*(X.length+1)) Q P ::
        (X.map (Tree.mapCol (shiftVal A.length (k*(X.length+1))))++Z.cols)) := by
  have g : (cap A P X Q).cols.drop (A.length+1)=X++[Q++[(A.length,Tree.empty)]] := by
    simp only [cap,Tree.cols,List.append_assoc,List.cons_append]
    rw [List.drop_append,List.drop_eq_nil_of_le (by omega : A.length≤A.length+1),
      Nat.add_sub_cancel_left]
    rfl
  simp only [ordStep,capStop,capRoot,Nat.add_sub_cancel_left,Bool.false_eq_true,if_false,
    Nat.sub_zero,g,Hole.fill]
  rw [replaceAt_eq_shift]
  simp only [shift,Tree.map,treeMapCols_eq_map,List.map_append,List.map_singleton]
  rw [ker_replaceAt_zero_zero _ _ (by simp),List.dropLast_concat]
  rfl

def start (X : List Column) : Forest := .node ([]::X)

def binder (w : Bool) (X : List Column) : Forest := cap [] [] X (pad w)

def run (w : Bool) (X : List Column) (k : Nat) (Z : Forest) : Forest :=
  .node (slide ((k-1)*(X.length+1)) [pad w]++slide (k*(X.length+1)) X++Z.cols)

theorem run_step (k : Nat) (Z : Forest) :
    ordStep (capStop [] X (pad w)) (capRoot []) (binder w X) [] k Z=run w X k Z := by
  rw [binder,cap_step]
  simp [run,slide,block,tops]

theorem run_out (u : IsStd (binder w X)) (n : Nat) :
    BTBMS.expand (binder w X) n=some (.node (([]::X)++(ordLoop (run w X) n Tree.empty).cols)) := by
  rw [binder,cap_out u (.inl rfl)]
  have h := funext fun k => funext fun Z => run_step (w:=w) (X:=X) k Z
  rw [←binder,h];rfl
#print axioms run_out

end BLBMS.Interval
