import Opening

/-! The ordinary matrix tape. A column is an actual list of parents.
    The projected matrix is computed before the return slots are inserted. -/
namespace WBM
open Columns

abbrev Grid := Nat → List Nat
def edges (g : Grid) : Edges := fun i r u => (g i)[r]? = some u

def readGrid (d : Nat) : Tape → Grid
  | [] => fun _ => []
  | c::t => fun i =>
    if i=t.length+1 then (if c.d=d then c.parents else []) else readGrid d t i

theorem readGrid_edges (d : Nat) (t : Tape) : edges (readGrid d t) = wires d t := by
  induction t with
  | nil => funext i r v; simp [edges,readGrid,wires]
  | cons c t ih =>
    funext i r v
    simp only [edges,readGrid,wires]
    by_cases e : i=t.length+1
    · by_cases h : c.d=d <;> simp [e,h]
    · exact (by simpa only [edges, if_neg e] using congrFun (congrFun (congrFun ih i) r) v)

def addBlock (p x r : Nat) (g : Grid) : Grid := fun i =>
  if i<x then g i
  else if i=x then (g x).take r ++ (g p).drop r
  else (g (p+(i-x))).map (shift p x)

theorem addBlock_edges {p x r g} (e : edges g x r p) :
    edges (addBlock p x r g) = insertAt p x r (edges g) := by
  have hl : r < (g x).length := (List.getElem?_eq_some_iff.mp e).1
  funext i k v
  apply propext
  simp only [edges,addBlock,insertAt]
  split
  · exact Iff.rfl
  split
  · have sz : ((g x).take r).length=r := by simp; omega
    by_cases hr : k<r
    · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt hr, if_pos hr]
    · rw [List.getElem?_append_right (by omega),List.getElem?_drop,sz,
          show r+(k-r)=k by omega, if_neg hr]
  · rw [List.getElem?_map]
    cases h : (g (p+(i-x)))[k]? <;> simp [eq_comm]

structure Layout where
  grid : Grid
  p : Nat
  x : Nat
  r : Nat
  left : p<x
  edge : edges grid x r p

namespace Layout
variable (L : Layout)
def span := L.x-L.p
def pivot (n : Nat) := L.p+n*L.span
def tip (n : Nat) := L.x+n*L.span
def stage : Nat → Grid
  | 0 => L.grid
  | n+1 => addBlock (L.pivot n) (L.tip n) L.r (stage n)

theorem positive : 0<L.span := Nat.sub_pos_of_lt L.left
theorem geometry (n : Nat) : L.pivot n < L.tip n ∧ L.pivot (n+1)=L.tip n ∧
    shift (L.pivot n) (L.tip n) (L.tip n)=L.tip (n+1) := by
  have e : L.p+L.span=L.x := by unfold span; have := L.left; omega
  unfold pivot tip
  rw [Nat.succ_mul]
  unfold shift
  have := L.left
  split <;> omega

theorem edge_tip (n : Nat) : edges (L.stage n) (L.tip n) L.r (L.pivot n) := by
  induction n with
  | zero => simpa [stage,tip,pivot] using L.edge
  | succ n ih =>
    obtain ⟨lt,mv,last⟩ := L.geometry n
    rw [stage,addBlock_edges ih,mv,←last]
    exact insert_pivot lt ih

theorem full (n : Nat) :
    blocks L.r n L.p L.x (edges L.grid) = ⟨L.tip n,edges (L.stage n)⟩ := by
  suffices ∀ j k, blocks L.r k (L.pivot j) (L.tip j) (edges (L.stage j)) =
      ⟨L.tip (j+k),edges (L.stage (j+k))⟩ from by
        simpa [tip,pivot,stage] using this 0 n
  intro j k
  induction k generalizing j with
  | zero => simp [blocks]
  | succ k ih =>
    have next := ih (j+1)
    rw [stage,addBlock_edges (L.edge_tip j),(L.geometry j).2.1,
        show j+1+k=j+(k+1) by omega] at next
    rw [blocks,(L.geometry j).2.2]
    exact next

theorem keep {n j : Nat} (le : j≤n) {i : Nat} (before : i<L.tip j) :
    L.stage n i = L.stage j i := by
  induction le with
  | refl => rfl
  | @step n _ ih =>
    have h : i<L.tip n := by
      unfold tip at *
      have := Nat.mul_le_mul_right L.span (show j≤n by assumption)
      omega
    simp only [stage,addBlock,if_pos h,ih]

end Layout
end WBM
