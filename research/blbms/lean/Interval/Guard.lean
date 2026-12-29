import Interval.Copy
/-! Within these ordinary expansions the unique initial empty column is exactly the one marked by the second translation. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def Guard (w : Bool) (X : List Column) := w=true → ∀ Q∈X, Q≠[]

theorem guard_tail (v : Guard w X) (n : Nat) : Guard w (tailBlock w X n) := by
  intro h
  subst w
  induction n with
  | zero => rw [tail_zero];exact v rfl
  | succ n ih =>
    rw [tail_succ]
    intro Q g
    rcases List.mem_append.mp g with g|g
    · exact v rfl Q g
    rcases List.mem_cons.mp g with rfl|g
    · simp [pad]
    obtain ⟨U,t,rfl⟩ := List.mem_map.mp g
    simp [treeMapCol_eq_map,ih U t]

theorem row_pure (a : Pure m w Q) (h : w=true → Q≠[]) :
    row w m Q=Tree.mapCol (shiftVal 0 m) Q := by
  by_cases g : Q=[]
  · subst Q;cases w
    · rfl
    exact (h rfl rfl).elim
  rw [row_ne g,raise_row_map,treeMapCol_eq_map]
  apply List.map_congr_left
  rintro ⟨p,H⟩ j
  change (p+m,raiseF w m H)=(shiftVal 0 m p,shift 0 m H)
  rw [a p H j,shiftVal,if_pos (Nat.zero_le _)]

theorem translate_guard (u : IsStd (start X)) (v : Guard w X) :
    X.map (row w m)=slide m X := by
  apply List.map_congr_left
  intro Q h
  obtain ⟨i,f⟩ := List.mem_iff_getElem?.mp h
  have hq : (start X).colAt ⟨[],i+1⟩=some Q := f
  exact row_pure (pure_col (std_inL u).2.1 hq) (fun j => v j Q h)

theorem tail_glue (u : IsStd (binder w X)) (v : Guard w X) (n : Nat) :
    start (tailBlock w X (n+1))=glue w ([]::X) (start (tailBlock w X n)) := by
  have y := IsStd.expand n u (binder_out u n)
  rw [tail_succ,start,start,glue_node,List.map_cons,row_nil,translate_guard y (guard_tail v n)]
  rfl

theorem binder_zero (u : IsStd (binder w X)) :
    BTBMS.expand (binder w X) 0=some (start X) := by rw [binder_out u,tail_zero]
#print axioms tail_glue

end BLBMS.Interval
