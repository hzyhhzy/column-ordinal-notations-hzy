import BLBMS.SeedGate
/-! Each active seed column has at most one active slot, including closed columns. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


namespace Seed

theorem closedZero (u : (top n).Closed i) (l : i < (seed n).length) : i=0 := by
  by_cases h : i=0
  · exact h
  rcases u with v|⟨v,k⟩
  · have r := (good n).column.bound
    change past (seed n) i ≤ atCol n at v
    change atCol n < (seed n).length at r
    rw [whole l (Nat.pos_of_ne_zero h)] at v
    omega
  cases n with
  | zero => exact v
  | succ n => contradiction

theorem slot_eq (m : (top n).Live (.slot i)) :
    i=if site (seed n) i=0 then 0 else site (seed n) i+1 := by
  rcases vertex m.2.2 with b|b
  · have c := closedZero (m.2.1 b.kind) b.bound
    change IsCol (seed n) i at b
    rw [b.site_eq,c,if_pos rfl]
  change IsHead (seed n) i at b
  obtain ⟨h,t⟩ := unique (b.at_owner (scope n))
  rw [b.site_eq,if_neg h]; exact t

theorem early (l : (top n).Live (.slot i)) (u : (top n).Live e)
    (w : Event.lt (seed n) e (.slot i)) :
    e=.start (site (seed n) i) ∨ Event.lt (seed n) e (.start (site (seed n) i)) := by
  rcases w with d|⟨a,t⟩
  · exact .inr (.inl d)
  cases e with
  | start r => exact .inl (congrArg _ a)
  | slot j =>
    have c := slot_eq u
    change site (seed n) j=site (seed n) i at a
    rw [a] at c
    have f := c.trans (slot_eq l).symm
    rw [f] at t
    exact (slotLt.irrefl _ _ t).elim

theorem solitary (m : IsHead (seed n) i) (d : j∈heads (seed n) (owner (seed n) i)) :
    j=i :=
  (unique d).2.trans (unique (m.at_owner (scope n))).2.symm

end Seed

#print axioms Seed.early
#print axioms Seed.solitary
end BLBMS
