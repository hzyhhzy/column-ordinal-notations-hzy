import Plan

/-! The deterministic stream of output columns. Cursor stores the latest
    ordinary column and the last lower-colour column at each offset. -/
namespace WBM
open WBM.Control
noncomputable section

structure Cursor where
  w : Tape
  last : Nat
  low : Nat → Nat

namespace Cursor
variable (z : Cursor)
def put (c : Cell) : Cursor := { z with w := c::z.w }
def advance (c : Cell) : Cursor := ⟨c::z.w,z.w.length+1,z.low⟩
def remember (o : Nat) (c : Cell) : Cursor :=
  ⟨c::z.w,z.last,fun u => if u=o then z.w.length+1 else z.low u⟩
def mark (d q b : Nat) (v : List Nat) : Cell :=
  ⟨⟨(d,q), b, b, markerTable d (atCol (history z.w) b)⟩,v⟩
end Cursor

namespace Plan
variable (P : Plan)

def beginAt : Cursor := ⟨P.t,0,fun _ => 0⟩

def front (s : Nat) := s=0 ∧ (2≤P.a.q ∨ P.copyList s≠[])

def downCell (s : Nat) (z : Cursor) : Cell :=
  let b := z.low (P.offset s)
  z.mark (P.a.d-1) (P.block s+1) b (List.replicate (P.block s+1) b)

def nextCell (s : Nat) (z : Cursor) : Cell :=
  z.mark P.a.d (min (P.copyList s).length (P.a.q-1)) z.last (P.copyList s)

def ordinary (s : Nat) (z : Cursor) : Cursor := open Classical in
  if P.front s then z.advance (seam P.a (P.copyList s))
  else if P.copyList s=[] then
    if P.a.d=1 then z.put blank else z.remember (P.offset s) (P.downCell s z)
  else z.advance (P.nextCell s z)

def inverse (v : Key) (y : Nat) : Wire := fun k i j =>
  v.data.rel k j i ∨ (0<k ∧ k≤P.a.d ∧ i=v.z ∧ j=y)

def backCell (z : Cursor) (v : Key) : Cell :=
  ⟨⟨altitude (v.base P.t),v.t,P.addr,P.inverse v (z.w.length+1)⟩,
    readGrid P.a.d P.t v.t⟩

theorem index {s} (h : ¬P.offset s<P.L.span) :
    P.offset s - P.L.span < P.items.length := by
  have e : P.offset s<P.L.span+P.items.length := Nat.mod_lt _ P.width_pos
  omega

def write (s : Nat) (z : Cursor) : Cursor :=
  if h : P.offset s<P.L.span then P.ordinary s z
  else z.put (P.backCell z (P.items.get ⟨_,P.index h⟩))

def build : Nat → Cursor
  | 0 => P.beginAt
  | s+1 => P.write s (build s)

def output (n : Nat) : Tape := (P.build (n * P.width)).w

theorem one_more (s : Nat) (z : Cursor) :
    ∃ c, (P.write s z).w = c::z.w := by
  unfold write ordinary
  split
  · split
    · exact ⟨_,rfl⟩
    · split
      · split <;> exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

theorem extends_by {i j} (h : i≤j) : Front (P.build i).w (P.build j).w := by
  induction h with
  | refl => exact .self _
  | @step j _ ih =>
    rw [build]
    obtain ⟨c,e⟩ := P.one_more j (P.build j)
    rw [e]; exact ih.more c

theorem longer {i j} (h : i≤j) : Front (P.output i) (P.output j) :=
  P.extends_by (Nat.mul_le_mul_right _ h)

@[simp] theorem len (s) : (P.build s).w.length=P.t.length+s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [build]
    obtain ⟨c,h⟩ := P.one_more s (P.build s)
    rw [h]; simp [ih,Nat.add_assoc]

theorem returned {v} (e : Selected P.a P.t v) (z : Cursor) :
    Return P.a P.t z.w (P.backCell z v) v.data.rel v.z := by
  refine ⟨e.left,rfl,e.select.choose_spec.1.link,rfl,e.same,e.size,?_⟩
  intro k i j pair
  rcases pair with old|new
  · exact .inl ⟨old,e.source _ _ _ old⟩
  · exact .inr new.2.2

theorem back_left {v} (e : Selected P.a P.t v) (z : Cursor)
    (h : P.t.length≤z.w.length) (i : Nat) (mem : i ∈ (P.backCell z v).parents) :
    i≤z.w.length := by
  obtain ⟨r,hv⟩ := List.mem_iff_getElem?.mp mem
  have hu : edges (readGrid P.a.d P.t) v.t r i := hv
  rw [readGrid_edges] at hu
  obtain ⟨_,b⟩ := Left.bounds P.ok.1 P.a.d
  have hi := (b _ _ _ hu).1
  have := e.left
  omega

end Plan
end
end WBM
