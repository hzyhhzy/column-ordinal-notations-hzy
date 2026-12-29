import Interval.Suffix
/-! Both ways to restore a suffix, with or without a hole in its last height. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def tops (r s : Nat) (U : Column) : Column := U.map fun x => (x.1,shift r s x.2)

def block (r t s : Nat) (Q U : Column) : Column :=
  Tree.mapCol (shiftVal r t) Q++tops r s U

def lastBlock (r t s : Nat) (Q U : Column) (k : Nat) (Z : Forest) : Column :=
  block r t s Q U.dropLast++
    (U.getLast?.map fun x => (x.1,replaceAt r s Z k x.2)).toList

theorem slide_tops (b : 0<m) :
    tops (r+m) s (raiseRow w m U)=raiseRow w m (tops r s U) := by
  induction U with
  | nil => rfl
  | cons z U ih =>
    obtain ⟨p,H⟩ := z
    unfold tops at *
    simp only [raise_head,List.map_cons,ih,shift_raise b]

theorem slide_block (b : 0<m) :
    block (r+m) t s (raiseRow w m Q) (raiseRow w m U)=raiseRow w m (block r t s Q U) := by
  rw [block,shift_row b,slide_tops b,block,raise_append]

theorem front_ne (v : Q≠[]) : block r t s Q U≠[] := by
  simp [block,treeMapCol_eq_map,v]

theorem mapped_block (b : 0<m) :
    block (r+m) t s (raiseRow w m Q) (suffix w m Q U)=row w m (block r t s Q U) := by
  by_cases h : Q=[]
  · subst Q
    cases U with
    | nil => cases w <;> rfl
    | cons z U =>
      rw [show suffix w m [] (z::U)=raiseRow w m (z::U) by cases z;rfl,
        slide_block b,row_ne (by simp [block,tops])]
  simp only [suffix,List.isEmpty_iff,if_neg h,slide_block b,row_ne (front_ne h)]

theorem mapped_lastBlock (b : 0<m) :
    lastBlock (r+m) t s (raiseRow w m Q) (suffix w m Q U) k (raiseF w m Z)=
      row w m (lastBlock r t s Q U k Z) := by
  cases U using List.reverseRecOn with
  | nil =>
    by_cases h : Q=[]
    · subst Q
      cases w
      · rfl
      change ([]++[(0,replaceAt (r+m) s (raiseF true m Z) k Tree.empty)] : Column)=pad true
      rw [replace_empty]
      rfl
    simp [lastBlock,suffix,h,row_ne (front_ne h)]
    exact slide_block (U:=[]) b
  | append_singleton U z =>
    obtain ⟨p,H⟩ := z
    rw [suffix_snoc]
    simp [lastBlock,slide_block b,slide_replace b]
#print axioms mapped_lastBlock

end BLBMS.Interval
