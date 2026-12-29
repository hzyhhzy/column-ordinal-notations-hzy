import Compare.Rebase
/-! The same boundary conditions hold at every paired head. This includes the gaps just filled. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}


def Through (a : Graph) (h x : Nat) (K : Nat → Prop) (y : Nat) :=
  FullChart a h K y ∧ y≤x

namespace ReadBand
variable (D : ReadBand a b h k K f a.length g)
include D

theorem open_down (v : Face a h x) (p : Through a h x K i) (W : Slot a r i)
    (d : j ∈ heads a r) (l : j≤x) (w : slotLt r j i) : Through a h x K j := by
  have s := D.left.1.toForm
  have H := D.basis.left
  refine ⟨?_,l⟩
  have M := (D.rows.slot p.1 W).1
  rcases D.which M with R|R
  · have q := D.endAt R
    have u : K i := by
      rcases D.which p.1 with u|u
      · exact u
      have z := u.1.in_slot W H
      exact (Nat.not_le_of_lt z.1 q).elim
    have b : j≤h := by
      apply Nat.le_of_not_lt
      intro t
      have z := (v.1.right t l).in_slot ⟨W.col,.inr d⟩ H
      exact Nat.not_le_of_lt z.1 q
    exact .inl (D.down u W d b w)
  exact (R.direct W.col s d).onChart

omit D in
theorem boundary (p : Face a h x)
    (w : past a i≤x) : past a i≤h ∨ h<i := by
  rcases Nat.lt_or_ge h i with l|l
  · exact .inr l
  left
  apply Nat.le_of_not_lt
  intro t
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.not_le_of_lt p.1.2 w
  exact Nat.not_le_of_lt ((show Within _ _ _ from ⟨l,t⟩).trans p.1).2 w

theorem open_body (p : Face a h x) (e : IsHead a x) :
    Bundle a b x (g x) (Through a h x K) g := by
  have s := D.left.1.toForm
  have rows : Rows a b (Through a h x K) g := by
    refine ⟨D.left,D.right,fun _ _ u v => D.rows.strict u.1 v.1,
      fun _ u => D.rows.col u.1,fun _ u => D.rows.head u.1,?_⟩
    intro i u H
    have P := D.rows.atCol u.1 H
    exact ⟨⟨P.1,Nat.le_trans (owner_le _ _) u.2⟩,P.2⟩
  refine ⟨⟨rows,⟨p.onChart,Nat.le_refl _⟩,rfl,fun _ v => v.2,
    fun _ _ _ v => D.open_down p v,?_,?_⟩,?_⟩
  · intro i r y v H l R
    obtain ⟨u,w⟩ := D.ray v.1 H (boundary p l) R
    exact ⟨⟨u,Nat.le_trans (R.index s) v.2⟩,w⟩
  · intro i v H l
    apply (D.allBodies v.1 H (boundary p l)).limit s
    exact fun _ _ t _ w => ⟨⟨w.1,Nat.le_trans t v.2⟩,w.2⟩
  apply (D.allBodies p.onChart e (.inr p.1.1)).limit s
  exact fun _ _ t _ w => ⟨⟨w.1,t⟩,w.2⟩

end ReadBand
#print axioms ReadBand.open_body
end BLBMS
