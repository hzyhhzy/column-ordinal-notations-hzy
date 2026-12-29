import Compare.NextRow
/-! The core correspondence never skips a whole column at a given level. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


structure Subrow (a : Graph) (h x : Nat) : Prop where
  col : IsCol a x
  inBody : Within a h x
  depth : (cell a x).depth=(cell a h).depth+1

namespace Subrow

theorem make (H : IsHead a h) (v : Within a h t)
    (d : (cell a t).depth=(cell a h).depth+1) : Subrow a h t := by
  refine ⟨⟨v.bound,?_⟩,v,d⟩
  have := H.kind
  simp [Cell.column,d] at *
  omega

theorem root (s : inScope a) (H : IsHead a h) (v : Within a h (h+1)) :
    Subrow a h (h+1) := by
  have w := v.depth
  have u := (scope_at s v.bound).1.resolve_left (by omega)
  rw [owner_is v.1 w (fun _ t p => by omega)] at u
  exact make H v u.symm

theorem face (A : Subrow a h t) : Face a h t := by
  refine ⟨A.inBody,?_⟩
  intro z v w
  have := v.depth;have := w.depth;have := A.depth
  omega

theorem core (s : Form a) (A : Subrow a h t) : Core a h t := A.face.clear (A.col.clear s)

theorem next (A : Subrow a h t) (q : IsCol a (past a t))
    (e : (cell a (past a t)).depth=(cell a h).depth+1) : Subrow a h (past a t) := by
  have l := A.inBody.1
  have d := past_gt A.col.bound
  refine ⟨q,⟨Nat.lt_trans l d,?_⟩,e⟩
  apply (past_spec (Nat.lt_trans l d) q.bound).mpr
  intro z m v
  rcases Nat.eq_or_lt_of_le v with rfl|v
  · omega
  rcases Nat.lt_or_ge t z with p|p
  · exact Nat.lt_trans A.inBody.depth (past_gap p v)
  exact (A.inBody.right m p).depth

end Subrow

namespace Parallel
variable (D : Parallel a h b k g R) (s : Form a) (S : Form b)
include D s S

theorem subrow (A : Subrow a h x) : Subrow b k (g x) := by
  have p := A.core s
  apply Subrow.make D.right ((D.image p).region S)
  have := D.depth p
  have := A.depth
  omega

theorem first_row (A : Subrow a h (h+1)) : g (h+1)=k+1 := by
  have p := (D.subrow s S A).inBody
  have X := Subrow.root S.scope D.right (p.right (Nat.lt_succ_self _) p.1)
  obtain ⟨i,m,e⟩ := D.onto (X.core S)
  have w := (D.leq m (A.core s)).mp (e.symm ▸ p.1)
  have j := (m.region s).1
  rwa [show h+1=i by omega]

theorem next_row (A : Subrow a h x) (B : Subrow a h (past a x)) :
    g (past a x)=past b (g x) := by
  have U := D.subrow s S A
  have V := D.subrow s S B
  have E := past_gt U.col.bound
  have l := D.strict (A.core s) (B.core s) (past_gt A.col.bound)
  have q := past_min l V.col.bound (Nat.le_of_eq (V.depth.trans U.depth.symm))
  have ii := V.inBody.right (Nat.lt_trans U.inBody.1 E) q
  have d := past_depth ii.bound
  have R : Subrow b k (past b (g x)) := Subrow.make D.right ii (by
    have := ii.depth;have := U.depth;omega)
  obtain ⟨y,m,e⟩ := D.onto (R.core S)
  rw [←e] at E q
  have u := (D.less (A.core s) m).mp E
  have v := (D.leq m (B.core s)).mp q
  have C := D.depth m
  rw [e,R.depth] at C
  have z := past_min u (m.bound s) (by have := A.depth;omega)
  rwa [show past a x=y by omega]

end Parallel
end BLBMS
