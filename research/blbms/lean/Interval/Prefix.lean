import Compare.Stitch
/-! Two prefix operations on BTBMS. The optional single zero entry replaces every empty column in the suffix. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def zeroHead : Nat × Forest := (0,Tree.empty)
def bare (p : Nat) : Column := [(p,Tree.empty)]
def pad (w : Bool) : Column := if w then [zeroHead] else []

mutual
def raiseF (w : Bool) (m : Nat) : Forest → Forest
  | .node L => .node (raiseCols w m L)
def raiseCols (w : Bool) (m : Nat) : List Column → List Column
  | [] => []
  | Q::X => (if Q.isEmpty then pad w else raiseRow w m Q)::raiseCols w m X
def raiseRow (w : Bool) (m : Nat) : Column → Column
  | [] => []
  | (p,H)::Q => (p+m,raiseF w m H)::raiseRow w m Q
end

def row (w : Bool) (m : Nat) (Q : Column) : Column :=
  if Q.isEmpty then pad w else raiseRow w m Q

def glue (w : Bool) (A : List Column) (E : Forest) : Forest :=
  .node (A++raiseCols w A.length E.cols)

@[simp] theorem raise_empty : raiseF w m Tree.empty=Tree.empty := rfl
@[simp] theorem raise_nil : raiseRow w m []=[] := rfl
@[simp] theorem raise_head : raiseRow w m ((p,H)::Q)=(p+m,raiseF w m H)::raiseRow w m Q := rfl
@[simp] theorem row_nil : row w m []=pad w := rfl
@[simp] theorem row_head : row w m ((p,H)::Q)=(p+m,raiseF w m H)::raiseRow w m Q := rfl
@[simp] theorem rcols_nil : raiseCols w m []=[] := rfl
@[simp] theorem rcols_cons : raiseCols w m (Q::X)=row w m Q::raiseCols w m X := rfl
@[simp] theorem rcols_map : raiseCols w m X=X.map (row w m) := by
  induction X <;> simp_all
theorem raise_node : raiseF w m (.node X)=.node (raiseCols w m X) := rfl
theorem raise_row_map :
    raiseRow w m Q=Q.map (fun x => (x.1+m,raiseF w m x.2)) := by
  induction Q with
  | nil => rfl
  | cons h Q ih => cases h;simp [ih]

@[simp] theorem raise_append : raiseRow w m (Q++U)=raiseRow w m Q++raiseRow w m U := by
  simp only [raise_row_map,List.map_append]
@[simp] theorem raise_length : (raiseRow w m Q).length=Q.length := by simp [raise_row_map]
@[simp] theorem row_snoc : row w m (Q++[(p,H)])=raiseRow w m Q++[(p+m,raiseF w m H)] := by
  simp [row]

theorem row_ne (v : Q≠[]) : row w m Q=raiseRow w m Q := by
  cases Q with | nil => contradiction | cons z => cases z;rfl

theorem raiseF_cols : (raiseF w m H).cols=H.cols.map (row w m) := by
  cases H;simp [raise_node,Tree.cols]
theorem glue_cols : (glue w A H).cols=A++H.cols.map (row w A.length) := by
  simp [glue,Tree.cols]
theorem glue_node :
    glue w A (.node X)=.node (A++X.map (row w A.length)) := by simp [glue,Tree.cols]

@[simp] theorem glue_nonempty (h : E≠Tree.empty) : glue w A E≠Tree.empty := by
  cases E
  simp_all [glue_node,Tree.empty]

#print axioms glue_nonempty

end BLBMS.Interval
