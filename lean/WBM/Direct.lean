import Blocks

/-! Physical moves, reading only finite column data. The active case records
    the first seam, each subsequent marked column, each triangle and each
    return. The passive case reads the ordinary insertion formula. -/
namespace WBM
open WBM.Control Columns

def cut (x : Cell) : Height := (x.d,x.q-1)
def seam (x : Cell) (P : List Nat) : Cell :=
  ⟨{x.control with h := cut x},P⟩

theorem lowered {x : Cell} {t : Tape} (h : 2≤x.q) :
    Below (cut x) (altitude (history (x::t))) :=
  Or.inr ⟨rfl,show x.q-1 < x.q by omega⟩

theorem col_prior {w : Word} {i : Nat} (c : Column) (hi : i≤w.length) :
    atCol (c::w) i = atCol w i := by
  have off : (c::w).length-i = (w.length-i)+1 := by simp; omega
  unfold atCol
  rw [off,List.drop_succ_cons]

/-- A column with an identity table on an earlier chain of marked columns. -/
structure Reset (t : Tape) (c : Cell) : Prop where
  eq : c.control.b=c.control.a
  diag : Diagonal (atCol (history t) c.control.b) c.control.m
  prev : Born (atCol (history t) c.control.b)

theorem Reset.born {c t} (r : Reset t c) : Born (history (c::t)) :=
  birth (w:=history t) (c:=c.control) r.eq r.diag r.prev

/-- A permitted inverse table. Source b is selected in the unmodified
    word. The pointer a always refers back to the first seam. -/
structure Return (x : Cell) (t : Tape) (w : Tape) (c : Cell) (m : Wire) (z : Nat) : Prop where
  b_lt : c.control.b<t.length+1
  source : c.control.a=t.length+1
  link : Link (history (x::t)) (atCol (history t) c.control.b) m
  same : c.control.h=altitude (atCol (history t) c.control.b)
  colour : c.d=x.d
  rows : x.q≤c.q
  table : ∀ k i j, c.control.m k i j →
    (m k j i ∧ j≤c.control.b) ∨ (i=z ∧ j=w.length+1)

/-- Write from left to right. The last parameter is the address of
    the latest ordinary column, skipping lower colours and returns. -/
inductive Run (x : Cell) (t : Tape) : Tape → Nat → Prop
  | first (P : List Nat) : Run x t (seam x P :: t) (t.length+1)
  | more {w l} {c : Cell} (run : Run x t w l) (colour : c.d=x.d)
      (rows : c.q<x.q) (b : c.control.b=l) (a : c.control.a=l)
      (diag : Diagonal (atCol (history w) l) c.control.m) :
      Run x t (c::w) (w.length+1)
  | lower {w l} {c : Cell} (run : Run x t w l)
      (low : c.d<x.d) (tri : 2≤c.q → Reset w c) : Run x t (c::w) l
  | back {w l m z} {c : Cell} (run : Run x t w l)
      (row : Return x t w c m z) : Run x t (c::w) l

theorem Run.size {x t w l} (r : Run x t w l) : t.length+1≤w.length ∧ l≤w.length := by
  induction r with
  | first => simp
  | more _ _ _ _ _ _ ih | lower _ _ _ ih | back _ _ ih => simp; omega

theorem Run.before {x t w l} (r : Run x t w l) {i : Nat} (hi : i≤t.length) :
    atCol (history w) i = atCol (history t) i := by
  induction r with
  | first P =>
    exact col_prior (seam x P).control (by simpa)
  | more r _ _ _ _ _ ih | lower r _ _ ih | back r _ ih =>
    have := r.size.1
    exact (col_prior _ (by simp; omega)).trans ih

theorem Run.origin {x t w l} (r : Run x t w l) :
    atCol (history w) (t.length+1) = clip (history (x::t)) (cut x) := by
  induction r with
  | first P =>
    have eq : (history (seam x P::t)).length = t.length+1 := by simp
    exact (eq ▸ col_self (history (seam x P::t)) :
      atCol (history (seam x P::t)) (t.length+1) = history (seam x P::t))
  | more r _ _ _ _ _ ih | lower r _ _ ih | back r _ ih =>
    exact (col_prior _ (by simpa using r.size.1)).trans ih

theorem Run.grows {x t w l} (r : Run x t w l) :
    Grows (altitude (history (x::t))) (clip (history (x::t)) (cut x))
      (atCol (history w) l) := by
  induction r with
  | first P =>
    rw [(Run.first (x:=x) (t:=t) P).origin]
    exact .start
  | @more w l c r colour rows b a diag ih =>
    have put := add_column (history w) c.control
    rw [a,b,decide_eq_true rfl] at put
    have e : w.length+1=(history (c::w)).length := by simp
    rw [e,col_self]
    exact .next ih put (.inr ⟨colour,rows⟩) diag
  | lower r _ _ ih | back r _ ih =>
    exact (col_prior _ (by rw [hist_length]; exact r.size.2)).symm ▸ ih


theorem Return.child {x t w c m z l} (bk : Return x t w c m z)
    (r : Run x t w l) (h : 2≤x.q) : Child (history (c::w)) (history (x::t)) := by
  have put := add_column (history w) c.control
  have b := bk.b_lt
  have ne : c.control.b≠c.control.a := by rw [bk.source]; omega
  rw [decide_eq_false ne,r.before (show c.control.b≤t.length by omega),
      bk.source,r.origin] at put
  have high : Below (cut x) (altitude (atCol (history t) c.control.b)) := by
    rw [←bk.same]
    have row := bk.rows
    exact .inr ⟨bk.colour.symm, show x.q-1<c.q by omega⟩
  refine Child.back (z:=z) (lowered h) high bk.link put ?_ bk.same
  intro k i j e
  have size : (atCol (history t) c.control.b).length = c.control.b := by
    simp [atCol]; omega
  have len : (history (c::w)).length = w.length+1 := by simp
  rw [size,len]
  exact bk.table _ _ _ e

theorem Run.write {x t w l} (r : Run x t w l) (pos : 0<x.d) (h : 2≤x.q) :
    Write x t w := by
  induction r with
  | first P =>
    exact .append .erase pos (Nat.le_refl _) (fun _ _ =>
      ⟨h,.grow (c:=cut x) (lowered h) .start⟩)
      (fun _ abs => False.elim (Nat.lt_irrefl _ abs))
  | @more w l c r colour rows b a diag ih =>
    have full := (Run.more r colour rows b a diag).grows
    have eq : w.length+1 = (history (c::w)).length := by simp
    rw [eq,col_self] at full
    exact .append ih pos (Nat.le_of_eq colour)
      (fun _ _ => ⟨h,.grow (lowered h) full⟩)
      (fun _ abs => False.elim (by omega))
  | lower r low tri ih =>
    exact .append ih pos (Nat.le_of_lt low) (fun _ eq => False.elim (by omega))
      (fun live _ => (tri live).born)
  | back r bk ih =>
    have col := bk.colour
    exact .append ih pos (Nat.le_of_eq col) (fun _ _ => ⟨h,bk.child r h⟩)
      (fun _ abs => False.elim (by omega))

inductive Idle (x : Cell) (t : Tape) : Tape → Prop
  | erase : Idle x t t
  | same {w} {c : Cell} (run : Idle x t w) (colour : c.d=x.d) (rows : c.q<2) :
      Idle x t (c::w)
  | lower {w} {c : Cell} (run : Idle x t w) (low : c.d<x.d)
      (tri : 2≤c.q → Reset w c) : Idle x t (c::w)

theorem Idle.write {x t w} (r : Idle x t w) (pos : 0<x.d) : Write x t w := by
  induction r with
  | erase => exact .erase
  | same _ eq rows ih =>
    exact .append ih pos (Nat.le_of_eq eq) (fun _ _ => False.elim (by omega))
      (fun _ _ => False.elim (by omega))
  | lower _ lt tri ih =>
    exact .append ih pos (Nat.le_of_lt lt) (fun _ _ => False.elim (by omega))
      (fun live _ => (tri live).born)

/-- A finite syntactic check of the moves needed for a concrete expansion.
    Parent columns may be omitted, and active blocks can have extra seams. -/
inductive Move : Tape → Tape → Prop
  | delete {x t} (ok : Left t) : Move t (x::t)
  | active {x : Cell} {t w l} (pos : 0<x.d) (h : 2≤x.q)
      (r : Run x t w l) (ok : Left w) : Move w (x::t)
  | quiet {x : Cell} {t w n} (pos : 0<x.d) (h : x.q<2)
      (r : Idle x t w) (ok : Left w)
      (copy : MatrixCopy n (matrix x.d w) (matrix x.d (x::t))) : Move w (x::t)

theorem Move.step {v w} (m : Move v w) : Step v w := by
  cases m with
  | delete ok => exact .replace .erase ok (fun _ _ => blank_drop rfl)
  | active pos h r ok => exact .replace (r.write pos h) ok (fun _ _ => False.elim (by omega))
  | quiet pos _ r ok copy => exact .replace (r.write pos) ok (fun _ _ => copy.passive)

theorem moves_accessible (d n : Nat) : Acc Move (triangle d n) := by
  suffices ∀ t, Acc Step t → Acc Move t from this _ (triangle_accessible d n)
  intro t v
  induction v with
  | intro t _ ih =>
    exact Acc.intro _ fun _ h => ih _ h.step

end WBM
