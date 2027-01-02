import Compare.Selection
/-! A first nested column and a sibling each extend the visible stack by one. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


def Appends (a : Graph) (t r : Nat) := visible a r = visible a t ++ [t]

namespace Appends
theorem of_top (H : t ∈ visible a r) (M : ∀ x, x ∈ visible a r → x≤t) : Appends a t r := by
  refine Asc.congr (asc_vis _ _) ?_ ?_
  · rw [Asc,List.pairwise_append]
    refine ⟨asc_vis _ _,by simp,?_⟩
    intro i v j w
    simp only [List.mem_singleton] at w
    exact w ▸ (visible_mem.mp v).1
  intro y
  rw [List.mem_append,List.mem_singleton]
  constructor
  · intro u
    rcases Nat.eq_or_lt_of_le (M _ u) with q|q
    · exact .inr q
    exact .inl (visible_back u q (Nat.le_of_lt (visible_mem.mp H).1))
  rintro (u|rfl)
  · exact visible_trans u H
  exact H

theorem succ (u : Appends a t r) : height a r=height a t+1 := by unfold Appends at u;simp [height,u]
theorem contains (u : Appends a t r) : t∈visible a r := by unfold Appends at u; simp [u]

theorem side (b : IsCol a x) (_q : IsCol a t) (v : past a x=t)
    (d : (cell a x).depth=(cell a t).depth) : Appends a x t := by
  have l : x<t := v ▸ past_gt b.bound
  apply of_top
  · refine visible_mem.mpr ⟨l,b.kind,?_⟩
    intro i u j
    rcases Nat.eq_or_lt_of_le j with rfl|m
    · exact Nat.le_of_eq d
    exact Nat.le_of_lt (past_gap u (v.symm ▸ m))
  intro i u
  apply Nat.le_of_not_gt
  intro m
  have := past_gap m (v.symm ▸ (visible_mem.mp u).1)
  have := visible_depth u
  omega

theorem first (s : inScope a) (E : IsHead a h) (C : IsCol a (h+1))
    (d : (cell a (h+1)).depth=(cell a h).depth+1) : Appends a (owner a h) (h+1) := by
  have R := E.ownerCol s
  have A := E.attached s
  have o := (head_mem (E.at_owner s)).2.2
  have J := A.1
  apply of_top
  · refine visible_mem.mpr ⟨by omega,R.kind,?_⟩
    intro j x y
    rcases Nat.eq_or_lt_of_le y with rfl|t
    · omega
    exact Nat.le_of_lt (A.right x (by omega)).depth
  intro j v
  obtain ⟨l,e,g⟩ := visible_mem.mp v
  apply Nat.le_of_not_gt
  intro w
  have z := (A.right w (by omega)).depth
  have m := g h (Nat.lt_of_le_of_ne (by omega) fun eq => E.not_col (eq ▸ (show IsCol a j from
    ⟨Nat.lt_trans l C.bound,e⟩))) (by omega)
  have k := E.kind
  simp only [Cell.column,beq_iff_eq] at e
  simp [Cell.column] at k
  omega

end Appends
end BLBMS
