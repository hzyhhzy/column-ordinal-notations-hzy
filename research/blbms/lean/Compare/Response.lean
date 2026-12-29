import Compare.Earliest
/-! Agreement of the first-hit characterization with the two-cursor scan on finite, nonincreasing queries. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


def FiniteQ (W : Query) : Prop := Noninc W ∧ ∀ w∈W, w≠⊤

theorem finite_mass : FiniteQ (mass n Q) := by
  refine ⟨mass_sorted,?_⟩
  intro w h
  have m := (nu_sublist (keys n Q)).subset h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
  exact WithTop.coe_ne_top

def answer (D : Stack) (W : Query) (x : Nat) : Option Nat :=
  (((D x).1[cursor (keys x (D x).1) W]?).map Prod.fst).or (D x).2

theorem exact_cursor (l : mass n U≤W) (h : W < mass n (U++[(p,H)])) (w : Noninc W) :
    cursor (keys n (U++(p,H)::V)) W=U.length := by
  refine cursor_unique w (by simp) ?_ (fun _ => ?_)
  · rw [←mass_cut,List.take_left];exact l
  rw [←mass_cut,List.take_append,Nat.add_sub_cancel_left,List.take_of_length_le (by omega)]
  exact h

theorem final_cursor (l : mass n U≤W) (w : Noninc W) : cursor (keys n U) W=U.length := by
  refine cursor_unique w (by simp) ?_ (by simp)
  rw [←mass_cut,List.take_length]
  exact l

theorem Hit.answer_eq (h : Hit D W n p) (w : Noninc W) : answer D W n=some p := by
  obtain ⟨U,l,g⟩ := h
  rcases g with g|⟨H,V,r,t⟩
  · simp [answer,g,final_cursor l w]
  unfold answer
  rw [r,exact_cursor l t w]
  simp

theorem answer_allows (h : answer D W n=some p) (w : Noninc W) : Allows D W n p := by
  unfold answer at h
  let Q := (D n).1
  let k := cursor (keys n Q) W
  rcases Nat.lt_or_ge k Q.length with a|a
  · have u : k < (keys n Q).length := by simpa
    have l := (cursor_spec (keys n Q) W w).2 u
    let e := Q[k]
    have t : Q[k]?=some e := List.getElem?_eq_getElem a
    change (Q[k]?.map Prod.fst).or (D n).2=some p at h
    have z : e.1=p := by simpa [t] using h
    have m : Q=Q.take k ++ e::Q.drop (k+1) := by
      rw [←List.drop_eq_getElem_cons a,List.take_append_drop]
    rw [←mass_cut,←List.take_append_getElem a] at l
    subst p
    exact .inr ⟨Q.take k,e.2,Q.drop (k+1),m,l⟩
  change (Q[k]?.map Prod.fst).or (D n).2=some p at h
  exact .inl (by simpa [List.getElem?_eq_none a] using h)

end ScanRead
end BLBMS
