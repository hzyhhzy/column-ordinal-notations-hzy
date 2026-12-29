import Interval.Height
/-! The only new source for the raw scan is the fixed zero marker. A nonempty query always consumes it. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def suffix (w : Bool) (m : Nat) (Q U : Column) : Column :=
  if Q.isEmpty then row w m U else raiseRow w m U

theorem suffix_snoc :
    suffix w m Q (U++[(p,H)])=raiseRow w m U++[(p+m,raiseF w m H)] := by
  unfold suffix
  split <;> simp

theorem suffix_ne (v : U≠[]) : suffix w m Q U≠[] := by simp [suffix,row_ne v,raise_row_map,v]

theorem min_cursor (r t : Nat) (H : Forest) (L : List Key) :
    cursor [relKey r Tree.empty] (relKey t H::L)=1 := by
  have g : relKey r Tree.empty ≤ relKey t H := by
    rcases (empty_le_forest H).eq_or_lt with e|e
    · rw [←e];exact le_rfl
    exact (relKey_empty_lt e).le
  rcases g.eq_or_lt with e|e
  · rw [e,cursor,if_neg (lt_irrefl _),if_pos rfl,cursor]
  rw [cursor,if_pos e,cursor]

theorem drop_cursor (v : Pure m w P) (u : Pure m w Q) :
    (row w m P).drop (cursor (raw (r+m) (row w m P)) (raw (t+m) (raiseRow w m Q)))=
      suffix w m Q (P.drop (cursor (raw r P) (raw t Q))) := by
  by_cases h : Q=[]
  · subst Q
    simp [raw,cursor_nil_right,suffix]
  by_cases a : P=[]
  · subst P
    obtain ⟨⟨p,H⟩,Q,rfl⟩ := List.exists_cons_of_ne_nil h
    cases w
    · simp [pad,suffix]
    change List.drop (cursor [relKey (r+m) Tree.empty]
      (relKey (t+m) (raiseF true m H)::raw (t+m) (raiseRow true m Q))) [zeroHead]=_
    rw [min_cursor];simp [suffix]
  rw [row_ne a,raised_cursor v u]
  simp [suffix,h,raise_row_map,List.map_drop]
#print axioms drop_cursor

end BLBMS.Interval
