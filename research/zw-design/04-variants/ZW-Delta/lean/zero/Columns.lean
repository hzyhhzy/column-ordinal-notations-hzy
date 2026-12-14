import Std

/-! The rules of the projected ZW-Δ0 control, adapted from ZW-r. Heights are the displayed positive integers.
A row stores the source column (which includes its height), an optional cut
and a map. Only indices below the length of the source table are read. -/
namespace ZWr

inductive Col where
  | mk (h : Nat) (rows : List (Col × Option Nat × (Nat → Nat)))

abbrev Wire := Col × Option Nat × (Nat → Nat)
abbrev Tbl := List Wire

def Col.h : Col → Nat | .mk h _ => h
def Col.tab : Col → Tbl | .mk _ t => t
@[simp] theorem Col.h_mk (h t) : (Col.mk h t).h = h := rfl
@[simp] theorem Col.tab_mk (h t) : (Col.mk h t).tab = t := rfl

def Wire.src (w : Wire) := w.1
def Wire.cut (w : Wire) := w.2.1
def Wire.f (w : Wire) := w.2.2
def Wire.base (w : Wire) := w.src.tab
def Wire.g (w : Wire) := w.src.h

def seed (h : Nat) : Col := .mk h []
def Tbl.row (T : Tbl) (i : Nat) : Wire := T[i]?.getD (seed 1,none,id)
def Tbl.grade (T : Tbl) (i : Nat) : Nat := (T.row i).g
def Native (T : Tbl) (i : Nat) := i<T.length ∧ (T.row i).base.length=i

def Wire.post (e : Wire) (u : Nat → Nat) : Wire := (e.src,e.cut,u ∘ e.f)

@[simp] theorem Wire.post_src (e : Wire) (u) : (e.post u).src = e.src := rfl
@[simp] theorem Wire.post_base (e : Wire) (u) : (e.post u).base = e.base := rfl
@[simp] theorem Wire.post_g (e : Wire) (u) : (e.post u).g = e.g := rfl
@[simp] theorem Wire.post_cut (e : Wire) (u) : (e.post u).cut = e.cut := rfl
@[simp] theorem Wire.post_f (e : Wire) (u j) : (e.post u).f j = u (e.f j) := rfl

def birth (t : Col) (p : Option Nat) : Wire := (t,p,id)
@[simp] theorem birth_src (t p) : (birth t p).src = t := rfl
@[simp] theorem birth_base (t p) : (birth t p).base = t.tab := rfl
@[simp] theorem birth_g (t p) : (birth t p).g = t.h := rfl
@[simp] theorem birth_cut (t p) : (birth t p).cut = p := rfl
@[simp] theorem birth_f (t p) : (birth t p).f = id := rfl

def marks (W : Tbl) :=
  (List.range W.length).filter (fun k => (W.row k).base.length == k)

/-- Use the j-th old native slot, or the immediately preceding slot.
There is no cut at the first birth. -/
def pointer (W : Tbl) : Nat → Option Nat
  | 0 => none
  | j+1 => some ((marks W)[j]?.getD (W.length+j))

/-- A first batch at grade at least three always cuts at its first slot. -/
def tip (X : Col) : Nat → Option Nat
  | 0 => none
  | j+1 => if X.tab.length=0 ∧ 3<X.h then some 0 else pointer X.tab (j+1)

/-- Column j in an unbounded growth batch. -/
def branch (X : Col) : Nat → Col
  | 0 => .mk (X.h-1) X.tab
  | j+1 => let t := branch X j
           .mk (X.h-1) (t.tab ++ [birth t (tip X j)])

@[simp] theorem branch_h (X j) : (branch X j).h = X.h-1 := by
  cases j <;> rfl

@[simp] theorem branch_len (X j) : (branch X j).tab.length=X.tab.length+j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [branch,ih,Nat.add_assoc]

def earlierLow (e : Wire) (i y : Nat) : Prop :=
  y<e.base.length ∧ e.base.grade y < e.base.grade i

def inverse (e : Wire) (i x : Nat) : Option Nat :=
  (List.range e.base.length).find?
    (fun y => decide (e.base.grade y < e.base.grade i ∧ e.f y=x))

def move (e : Wire) (i x : Nat) : Nat :=
  if x<i then x else (inverse e i x).getD (e.base.length+x)

def splice (V W : Tbl) (u : Nat → Nat) : Tbl :=
  V ++ W.map (fun a => a.post u)

def join (W : Tbl) (e : Wire) (i : Nat) : Col :=
  .mk e.g (splice e.base W (move e i))

def back (W : Tbl) (e : Wire) : Col :=
  match e.cut with
  | none => e.src
  | some i => if e.f i = i then join W e i else e.src

/-- Exact set of individual children, no validity or proof guard. -/
inductive Child : Col → Col → Prop where
  | grow {X} (high : 2<X.h) (j : Nat) : Child (branch X j) X
  | one {X} (two : X.h=2) : Child (seed 1) X
  | ret {X} (two : X.h=2) {j : Nat} (hj : j<X.tab.length) :
    Child (back X.tab (X.tab.row j)) X

/-! Some elementary table identities. -/
theorem Tbl.row_lt {T : Tbl} {i : Nat} (hi : i<T.length) : T.row i = T[i] := by
  simp [Tbl.row,hi]

theorem tbl_left {V W : Tbl} {i} (lt : i<V.length) :
    (V++W).row i = V.row i := by
  simp only [Tbl.row,List.getElem?_append_left lt]

theorem tbl_right (V W : Tbl) (i : Nat) :
    (V++W).row (V.length+i) = W.row i := by
  simp [Tbl.row,List.getElem?_append_right]

theorem tbl_add (V : Tbl) (e : Wire) : (V++[e]).row V.length = e := by
  simp [Tbl.row]

@[simp] theorem splice_len (V W u) : (splice V W u).length=V.length+W.length := by
  simp [splice]

theorem sp_left {V W : Tbl} {u i} (lt : i<V.length) :
    (splice V W u).row i = V.row i := tbl_left lt

theorem sp_right {V W : Tbl} {u i} (lt : i<W.length) :
    (splice V W u).row (V.length+i) = (W.row i).post u := by
  rw [splice,tbl_right,Tbl.row_lt (by simpa using lt),Tbl.row_lt lt,List.getElem_map]

theorem native_left {V W : Tbl} {i} (hn : Native V i) :
    Native (V++W) i := by
  refine ⟨by simp; exact Nat.lt_add_right _ hn.1,?_⟩
  rw [tbl_left hn.1,hn.2]

theorem sp_native {V W : Tbl} {u i} (hn : Native V i) :
    Native (splice V W u) i := native_left hn

theorem take_eq {T : Tbl} {n} (short : n ≤ T.length) :
    (T.take n).length=n := by simp [Nat.min_eq_left short]

theorem row_take {T : Tbl} {i n} (lt : i<n) : Tbl.row (T.take n) i=T.row i := by
  simp [Tbl.row,lt]

theorem table_ext {V W : Tbl} (len : V.length=W.length)
    (same : ∀ i, i<V.length → V.row i=W.row i) : V=W := by
  apply List.ext_getElem len
  intro i vi wi
  simpa [Tbl.row_lt vi,Tbl.row_lt wi] using same i vi

end ZWr
