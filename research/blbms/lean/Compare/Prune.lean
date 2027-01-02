import Compare.Traverse
/-! Legal BTBMS repairs delete entries and keep the physical reading, including all references. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}

theorem subheads (e : Q.Sublist V) (g : PickHeads a t j V) : PickHeads a t j Q := by
  induction e generalizing j with
  | slnil => exact .nil
  | @cons _ _ x _ ih =>
    rcases x with ⟨p,H⟩
    obtain ⟨i,_,l,_,_,w⟩ := g.first
    exact (ih w).lower l.le
  | @cons_cons _ _ x _ ih =>
    rcases x with ⟨p,H⟩
    obtain ⟨i,m,l,r,h,w⟩ := g.first
    exact .cons m l r h (ih w)

theorem change_col (f : Column → Column) (h : ∀ t j Q, PickHeads a t j Q → PickHeads a t j (f Q))
    (g : PickCols a d t X) (k : Nat) : PickCols a d t (X.modify k f) := by
  induction X generalizing t k with
  | nil => cases k <;> exact .nil
  | cons Q X ih =>
    obtain ⟨e,l,u,v⟩ := g.first
    cases k with
    | zero => exact .cons e l (h _ _ _ u) v
    | succ k => exact .cons e l u (ih v k)

theorem change_entry (f : Forest → Forest)
    (h : ∀ d t H, PickCols a d t (Tree.cols H) → PickCols a d t (Tree.cols (f H)))
    (g : PickHeads a t j Q) (k : Nat) :
    PickHeads a t j (Q.modify k fun e => (e.1,f e.2)) := by
  induction Q generalizing j k with
  | nil => cases k <;> exact .nil
  | cons x Q ih =>
    rcases x with ⟨p,H⟩
    obtain ⟨i,m,l,r,u,v⟩ := g.first
    cases k with
    | zero => exact .cons m l r (h _ _ _ u) v
    | succ k => exact .cons m l r u (ih v k)

theorem edit_column (f : Column → Column) (h : ∀ Q, (f Q).Sublist Q)
    (π : List (Nat × Nat)) (g : PickCols a d t H.cols) :
    PickCols a d t (modifyColAux f π k H).cols := by
  induction π generalizing d t H with
  | nil =>
    cases H
    exact change_col f (fun _ _ Q u => subheads (h Q) u) g k
  | cons x π ih =>
    rcases x with ⟨i,j⟩
    cases H
    exact change_col (fun Q => Q.modify j fun e => (e.1,modifyColAux f π k e.2))
      (fun _ _ _ u => change_entry _ (fun _ _ _ => ih) u j) g i

theorem read_move (v : Picks a H) (m : Closure.Move) : Picks a (applyMove H m) := by
  unfold applyMove applyMoveBody
  split
  · split
    · rename_i h
      apply edit_column _ _ _ v
      intro Q
      have l := List.Sublist.append (List.Sublist.refl (Q.take m.i))
        (List.drop_sublist (m.j-m.i) (Q.drop m.i))
      rwa [List.drop_drop,Nat.add_sub_of_le h.1.le,List.take_append_drop] at l
    exact v
  exact v

theorem read_moves (v : Picks a H) (ms : List Closure.Move) : Picks a (applyMoves H ms) := by
  induction ms generalizing H with
  | nil => exact v
  | cons m ms ih => exact ih (read_move v m)

theorem read_cap (w : AdmCap E) (v : Picks a (litCap E w.col w.cut w.par)) :
    Picks a w.H := read_moves v w.moves

end ScanRead
end BLBMS
