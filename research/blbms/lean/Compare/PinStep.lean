import Compare.Holder
/-! A least holder forces every address on the selected final branch to be direct. The pin follows that branch. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


theorem past_earlier_head (m : x ∈ heads a t) (v : y ∈ heads a t) (l : x<y) :
    past a x ≤ y :=
  past_min l (head_within v).bound (by rw [(head_spec.mp v).2,(head_spec.mp m).2];omega)

theorem Keeps.closed_row (D : Keeps a b (past a t)) (c : IsCol a t)
    (e : IsCol b (past a t)) (l : (cell b (past a t)).depth=(cell a t).depth) :
    past b t=past a t := by
  have p := past_gt c.bound
  apply Nat.le_antisymm (past_min p e.bound (by rw [←D.depth p,l];omega))
  apply Classical.byContradiction
  intro z
  have k := Nat.lt_of_not_ge z
  have h := D.symm.past_eq k
  omega

def ColPin (a : Graph) (d t : Nat) (X : List Column) :=
  ReadPin a t fun b => PickCols b d t X
def HeadPin (a : Graph) (t j n : Nat) (Q : Column) :=
  ReadPin a n fun b => PickHeads b t j Q
def Ahead (a : Graph) (t j n : Nat) :=
  ∀ ⦃x⦄, x ∈ heads a t → j<x → n≤x

theorem ColPin.tail (D : ColPin a d t (Q::X)) (e : IsCol a t)
    (l : (cell a t).depth=d) (w : PickHeads a t t Q) (ne : X≠[]) :
    ColPin a d (past a t) X := by
  apply ReadPin.tighter D (Nat.le_of_lt (past_gt e.bound))
  intro b _ v h
  have p := past_gt e.bound
  cases X with
  | nil => contradiction
  | cons A X =>
    have q := v.closed_row e h.first.1 (h.first.2.1.trans l.symm)
    exact .cons (v.col p e) ((v.depth p).symm.trans l)
      (v.line w e (Nat.le_refl _)) (q.symm ▸ h)

theorem ColPin.here (D : ColPin a d t [Q]) (e : IsCol a t) (l : (cell a t).depth=d) :
    HeadPin a t t (t+1) Q := by
  apply ReadPin.tighter D (Nat.le_succ _)
  intro b _ v h
  exact .cons (v.col (Nat.lt_succ_self _) e) ((v.depth (Nat.lt_succ_self _)).symm.trans l)
    h .nil

theorem HeadPin.tail (D : HeadPin a t j n ((p,H)::Q))
    (e : IsCol a t) (u : i ∈ heads a t) (h : j<i) (z : n≤i)
    (g : Decodes a i p) (w : BodyPick a i H) : HeadPin a t i (past a i) Q := by
  have E := e.head u
  have r := past_gt E.bound
  apply ReadPin.tighter D (Nat.le_trans z (Nat.le_of_lt r))
  intro b _ v m
  exact .cons ((v.mem r).mp u) h (v.gets E (Nat.le_refl _) g)
    (v.body E (Nat.le_refl _) w) m

theorem HeadPin.plain (D : HeadPin a t j n [(p,H)])
    (R : Retrieve a) (e : IsCol a t) (u : i ∈ heads a t) (h : j<i) (z : n≤i)
    (g : Decodes a i p) (w : BodyPick a i H) : (cell a i).addr=p := by
  apply Classical.byContradiction
  intro f
  obtain ⟨b,s,v,m,d,c⟩ := R (e.head u) g f w
  rw [owner_equal u] at m
  exact D s z v (.cons m h d c .nil)

theorem HeadPin.body (D : HeadPin a t j n [(p,H)])
    (e : IsCol a t) (u : i ∈ heads a t) (h : j<i) (z : n≤i) (f : (cell a i).addr=p) :
    ColPin a ((cell a i).depth+1) (i+1) H.cols := by
  have r := Nat.lt_succ_self i
  apply ReadPin.tighter D (Nat.le_trans z (Nat.le_succ _))
  intro b s v m
  rw [←f,v.addr r]
  rw [v.depth r] at m
  exact .cons ((v.mem r).mp u) h (.direct s.ok.1.scope (v.head r (e.head u))) m .nil

end BLBMS
