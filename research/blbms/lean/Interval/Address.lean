import Interval.Prefix
/-! A prefix changes only the first coordinate of an address. Resolution commutes with this change even at an open owner. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


abbrev Steps := List (Nat × Nat)

def movePath (m : Nat) : Steps → Steps
  | [] => []
  | (c,i)::π => (c+m,i)::π

def inc (m : Nat) (π : Steps) := if π=[] then m else 0

def move (m : Nat) (C : ColAddr) : ColAddr := ⟨movePath m C.path,C.col+inc m C.path⟩

@[simp] theorem moved_len : (movePath m π).length=π.length := by
  cases π <;> simp [movePath]

theorem move_num : (move m C).num 0=C.num 0+m := by
  rcases C with ⟨π,c⟩
  cases π <;> simp [move,ColAddr.num,movePath,inc]
  omega

theorem move_snoc : movePath m (π++[(c,i)])=movePath m π++[(c+inc m π,i)] := by
  cases π <;> simp [movePath,inc]

theorem move_path_child : movePath m (EntryAddr.heightPath ⟨C,i⟩) =
    EntryAddr.heightPath ⟨move m C,i⟩ := by rw [EntryAddr.heightPath,move_snoc];rfl

theorem move_on (v : C.OnStack T) : (move m C).OnStack (move m T) := by
  rcases v with ⟨k,c,i,j,s,l⟩|⟨z,l⟩
  · left
    have w : (movePath m C.path)[k]?=some (c+inc m (C.path.take k),i) := by
      cases g : C.path with
      | nil => simp [g] at j
      | cons e Y =>
        obtain ⟨p,q⟩ := e
        rw [g] at j
        cases k with
        | zero => simp at j;obtain ⟨rfl,rfl⟩ := j;rfl
        | succ k => simp [movePath,inc];simpa using j
    refine ⟨_,_,_,w,?_,?_⟩
    · change movePath m T.path=(movePath m C.path).take k
      rw [s]
      cases k <;> cases C.path <;> simp [movePath]
    · change T.col+inc m T.path≤_
      rw [s]
      omega
  right
  simp [move,z,l]

theorem move_resolve (v : C.resolve 0 r=some T) :
    (move m C).resolve 0 (r+m)=some (move m T) := by
  obtain ⟨h,q⟩ := (ColAddr.resolve_spec _ _ _ _).mp v
  exact (ColAddr.resolve_spec _ _ _ _).mpr ⟨move_on h,by rw [move_num,q]⟩

def moved (w : Bool) (m : Nat) (sd : StopData) : StopData :=
  ⟨sd.depth, move m sd.col, sd.t+m, sd.r+m,raiseRow w m sd.Q⟩

theorem move_test (h : sd.depth=sd.col.path.length) :
    specialStop (moved w m sd)=specialStop sd := by
  cases v : sd.col.path with
  | nil =>
    rw [v] at h
    simp [specialStop,moved,h]
  | cons =>
    have q : (raiseRow w m sd.Q).isEmpty=sd.Q.isEmpty := by simp [raise_row_map]
    simp only [specialStop,moved,q,move, v,inc,List.cons_ne_nil,if_false,Nat.add_zero]
    have u : (sd.r+m+sd.col.col+1 == sd.t+m) = (sd.r+sd.col.col+1 == sd.t) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      omega
    rw [u]

#print axioms move_resolve

end BLBMS.Interval
