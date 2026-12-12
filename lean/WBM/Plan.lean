import Directory

/-! A plan reads the last row once. The matrix part is laid out on a
    tape with no return slots. Inserting the slots is an increasing
    change of addresses that fixes all old columns. -/
namespace WBM
open WBM.Control Columns

def LeftGrid (g : Grid) := ∀ i r v, edges g i r v → v<i

theorem LeftGrid.atRow {g} (ok : LeftGrid g) {i v} (e : v ∈ g i) : v<i := by
  obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp e
  exact ok _ _ _ h

theorem LeftGrid.expand {g p x r} (ok : LeftGrid g) (px : p<x) (e : edges g x r p) :
    LeftGrid (addBlock p x r g) := by
  intro i k v h
  rw [addBlock_edges e] at h
  unfold insertAt at h
  split at h
  · exact ok i k v h
  split at h
  · rename_i eq
    split at h
    · have := ok _ _ _ h; omega
    · have := ok _ _ _ h; omega
  · obtain ⟨u,z,rfl⟩ := h
    have := ok _ _ _ z
    unfold shift
    split <;> omega

theorem Layout.left_grid (L : Layout) (h : LeftGrid L.grid) (n : Nat) :
    LeftGrid (L.stage n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.expand (L.geometry n).1 (L.edge_tip n)

structure Plan where
  a : Cell
  t : Tape
  pos : 0<a.d
  ok : Left (a::t)
  someRow : a.parents ≠ []

namespace Plan
variable (P : Plan)

def root := P.a.parents.getLast P.someRow
def row := P.a.parents.length-1
def addr := P.t.length+1
def grid := readGrid P.a.d (P.a::P.t)

theorem earlier : P.root<P.addr :=
  Nat.lt_succ_of_le (P.ok.2 _ (List.getLast_mem P.someRow))

theorem rootEdge : edges P.grid P.addr P.row P.root := by
  rw [grid,readGrid_edges]
  have h : P.a.parents[P.row]?=some P.root := by
    rw [List.getElem?_eq_getElem (by
      have := List.length_pos_iff.mpr P.someRow
      unfold row; omega)]
    simp [row,root,List.getLast_eq_getElem]
  simp [wires,addr,h]

def L : Layout := ⟨P.grid,P.root,P.addr,P.row,P.earlier,P.rootEdge⟩

theorem ok_grid : LeftGrid P.grid := by
  intro i k u h
  rw [grid,readGrid_edges] at h
  obtain ⟨_,e⟩ := P.ok.bounds P.a.d
  exact (e i k u h).1

noncomputable section

def items := directory P.a P.t
def width := P.L.span + P.items.length
def block (s : Nat) := s / P.width
def offset (s : Nat) := s % P.width

theorem width_pos : 0<P.width := Nat.lt_of_lt_of_le P.L.positive (Nat.le_add_right ..)

def widen (i : Nat) := i + (i-P.addr)/P.L.span * P.items.length

theorem widen_strict {i j : Nat} (ij : i<j) : P.widen i<P.widen j := by
  have := Nat.mul_le_mul_right P.items.length (Nat.div_le_div_right
    (show i-P.addr≤j-P.addr by omega) (c:=P.L.span))
  unfold widen
  omega

def column (s : Nat) := P.L.tip (P.block s)+P.offset s

theorem column_eq {s} (h : P.offset s<P.L.span) :
    P.widen (P.column s)=P.addr+s := by
  have sz : (P.column s-P.addr)/P.L.span=P.block s := by
    have eq : P.column s-P.addr=P.offset s+P.L.span*P.block s := by
      change P.addr+P.block s*P.L.span+P.offset s-P.addr=_
      rw [Nat.mul_comm]; omega
    rw [eq,Nat.add_mul_div_left _ _ P.L.positive,Nat.div_eq_of_lt h,Nat.zero_add]
  unfold widen
  rw [sz]
  have sp : P.offset s+P.block s*P.width=s := by
    unfold block offset
    rw [Nat.mul_comm]
    exact Nat.mod_add_div ..
  rw [width,Nat.mul_add] at sp
  change P.addr+P.block s*P.L.span+P.offset s+P.block s*P.items.length=P.addr+s
  omega

def copyList (s : Nat) := (P.L.stage (P.block s+1) (P.column s)).map P.widen

theorem copy_prior {s} (h : P.offset s<P.L.span) (i) (hi : i ∈ P.copyList s) :
    i<P.addr+s := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  rw [←P.column_eq h]
  exact P.widen_strict ((P.L.left_grid P.ok_grid _).atRow hj)

theorem quiet {s} (low : P.a.q<2) :
    P.offset s<P.L.span ∧ P.width=P.L.span ∧ P.column s=P.addr+s ∧
    P.copyList s=P.L.stage (P.block s+1) (P.addr+s) := by
  have w : P.width=P.L.span := by simp [width,items,directory_nil _ low]
  have wide : P.widen=id := by funext i; simp [widen,items,directory_nil _ low]
  have off : P.offset s<P.L.span := w ▸ (Nat.mod_lt s P.width_pos)
  have col := P.column_eq off
  rw [wide,id_eq] at col
  exact ⟨off,w,col,by simp [copyList,col,wide]⟩

end
end Plan
end WBM
