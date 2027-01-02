import Compare.Strip
/-! A rightmost route, stopping just before its final column. Side columns are complete, each open head is read directly. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


theorem Strip.before (u : Strip a t n h Q) (l : j<n) (w : PickHeads a t (h-1) V) (b : n≤h) :
    PickHeads a t j (Q++V) := by
  induction u generalizing j with
  | nil => exact w.lower (by omega)
  | cons e r k g f _ ih =>
    exact .cons e (lt_of_lt_of_le l r) g f (ih (Nat.lt_succ_self _) w k)

theorem Strip.chain (u : Strip a t n h Q) (l : j<n) (m : x∈heads a t)
    (w : h≤x) (b : n≤h) (r : Decodes a x p) (f : BodyPick a x H) :
    PickHeads a t j (Q++[(p,H)]) :=
  u.before l (.cons m (by omega) r f .nil) b

inductive Ribbon (a : Graph) (t : Nat) : Nat → Nat → List Column → Prop where
  | stop {Q : Column} (c : IsCol a t) : Ribbon a t t 0 [Q]
  | side {c k : Nat} {Q : Column} {X : List Column}
      (col : IsCol a c) (read : PickHeads a c c Q)
      (level : (cell a (past a c)).depth=(cell a c).depth)
      (tail : Ribbon a t (past a c) k X) : Ribbon a t c k (Q::X)
  | inner {c x p k : Nat} {U : Column} {X : List Column}
      (col : IsCol a c) (mem : x∈heads a c) (addr : (cell a x).addr=p)
      (left : Strip a c (c+1) x U)
      (level : (cell a (x+1)).depth=(cell a x).depth+1)
      (tail : Ribbon a t (x+1) k X) : Ribbon a t c (k+1) [U++[(p,.node X)]]

variable {c : Nat}

theorem Ribbon.first (u : Ribbon a t c k X) : IsCol a c := by cases u <;> assumption

theorem Ribbon.ne (u : Ribbon a t c k X) : X≠[] := by cases u <;> simp

theorem Ribbon.le (u : Ribbon a t c k X) : c≤t := by
  induction u with
  | stop => exact le_rfl
  | side C _ _ _ ih => exact (past_gt C.bound).le.trans ih
  | inner _ m _ _ _ _ ih => exact (head_mem m).1.le.trans ((Nat.le_succ _).trans ih)

theorem Ribbon.level (u : Ribbon a t c k X) :
    (cell a t).depth=(cell a c).depth+2*k := by
  induction u with
  | stop => simp
  | side C _ v _ ih => rw [ih,v]
  | inner _ m _ _ v _ ih => rw [ih,v,(head_mem m).2.2];omega

theorem Ribbon.cut (u : Ribbon a t c k X) (s : Form a) (v : Same a b n) (l : t<n) :
    Ribbon b t c k X := by
  have A := v.keeps s
  induction u with
  | stop C => exact .stop (A.col l C)
  | side C w d H ih =>
    have e := H.le.trans_lt l
    have q := (past_gt C.bound).trans e
    have z := A.past_eq e
    exact .side (A.col q C) (A.line w C e.le) (by rw [←z,←A.depth e,←A.depth q,d])
      (by rwa [←z])
  | inner C m r w d H ih =>
    have e := H.le.trans_lt l
    have q := (Nat.lt_succ_self _).trans e
    exact .inner (A.col ((head_mem m).1.trans q) C) ((A.mem q).mp m)
      ((A.addr q).symm.trans r) (w.close A C (fun _ g h => (past_earlier_head g m h).trans q.le))
      (by rw [←A.depth e,←A.depth q,d]) ih

#print axioms Ribbon.cut

end ScanRead
end BLBMS
