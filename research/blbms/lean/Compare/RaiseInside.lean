import Compare.Emulate
/-! Transport a whole height from its original occurrence, including every internal active test. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {e : EntryAddr}

theorem Begins.raised (h : Begins (some s) Q) (l : r≤s) :
    Begins (some (s+d)) (raiseRow r d Q) := by
  intro n a
  cases a
  obtain ⟨p,H,V,t,g⟩ := h _ rfl
  rw [t]
  exact ⟨shiftVal r d p,_,_,rfl,by rw [shift_at (l.trans g)];omega⟩

theorem contained_lt (h : e.Contains C) : e.col.num 0<C.num 0 :=
  ColAddr.num_lt_of_onStack 0 (onStack_of_container ((ColAddr.container_spec e.col C e).mpr ⟨rfl,h⟩))

theorem contained_inside (h : e.Contains C) : e.Contains (inside C k) :=
  List.IsPrefix.trans h (List.prefix_append _ _)

mutual
theorem raise_cols (g : InL E) (w : e∈E.entryAddrs)
    {C : ColAddr} {D A : Stack} {X : List Column} {s : Nat}
    (u : e.Contains C) (a : Align E C D) (f : SuffixAt E C X)
    (R : Emulates D A (C.num 0) (e.col.num 0) d (cap E e))
    (l : e.col.num 0≤s) (first : ∀ Q∈X, Begins (some s) Q) :
    LegalCols A (C.num 0+d) (some (s+d)) (Tree.mapCols (shiftVal (e.col.num 0) d) X) := by
  match X with
  | [] => exact .nil
  | Q::X =>
    refine .cons ((first Q (by simp)).raised l) (raise_heads g w (U:=[]) u a f.first R) ?_
    have x := R.push_row (contained_lt u).le Q none

    have t := raise_cols g w (C:=after C) u (a.next f.first) f.next
      (A:=push A (C.num 0+d) (raiseRow (e.col.num 0) d Q) none)
      (by rw [after_num];exact x) l (fun T h => first T (by simp [h]))
    rwa [after_num,Nat.add_right_comm] at t
termination_by sizeOf X
decreasing_by all_goals (simp <;> omega)

theorem raise_heads (g : InL E) (w : e∈E.entryAddrs)
    {C : ColAddr} {D A : Stack} {U Q : Column}
    (u : e.Contains C) (a : Align E C D) (f : E.colAt C=some (U++Q))
    (R : Emulates D A (C.num 0) (e.col.num 0) d (cap E e)) :
    LegalHeads A (C.num 0+d) (raiseRow (e.col.num 0) d U) (raiseRow (e.col.num 0) d Q) := by
  match Q with
  | [] => exact .nil
  | (p,.node Y)::Q =>
    refine .cons (a.raised_pass g w u R f) ?_ ?_
    · have l := (contained_lt u).le
      have x := R.push_row l U (some p)
      have t := raise_cols g w (contained_inside u) (a.child f) (child_suffix f)
        (A:=push A (C.num 0+d) (raiseRow (e.col.num 0) d U) (some (shiftVal (e.col.num 0) d p)))
        (by rw [inside_num];exact x) l (child_begins g.2.1 f)
      rw [inside_num,Nat.add_right_comm] at t
      rw [map_cols]
      exact t
    have t := raise_heads g w (U:=U++[(p,.node Y)]) (Q:=Q) u a (by simpa using f) R
    rw [raised_append] at t
    exact t
termination_by sizeOf Q
decreasing_by all_goals first | (simp <;> omega) | (simp [Tree.cols]; omega)
end

end ScanRead
end BLBMS
