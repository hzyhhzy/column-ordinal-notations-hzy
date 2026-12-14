import Transport

/-! The bottom level uses induction on a natural number. The incoming
prefix at a cut of grade two is precisely the entire source table. -/
namespace ZWr

def BelowTwo (W : Tbl) (b : Nat) : Prop :=
  ∀ x, x<W.length → ∀ j, (W.row x).cut=some j → (W.row x).f j=j →
    Native W j → W.grade j=2 → j<b

theorem below_two (W) : BelowTwo W W.length :=
  fun _ _ _ _ _ n _ => n.1

namespace Pairing
variable {D N i b : Nat} {W : Tbl} {e : Wire}
variable (P : Pairing D N W e i)
include P

theorem recovered (lo : e.base.grade i=2) : Keeps e.base W := by
  have endpt := (P.terminal lo).2
  have z := P.right.1
  exact ⟨by omega,fun x xt => (P.prior _ (by omega)).symm⟩

theorem bottom (lo : e.base.grade i=2) :
    BelowTwo (join W e i).tab i := by
  intro x xt j cut eq n _
  have endpt := (P.terminal lo).2
  by_cases lt : x<e.base.length
  · have data := P.join_legal.shape _ xt
    have h := (data.marked j cut).1
    have q := data.size
    omega
  rw [join_tab,splice_len] at xt
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lt)
  have ht : t<W.length := by omega
  rw [join_tab,sp_right ht,Wire.post_f] at eq
  by_cases small : (W.row t).f j < i
  · rw [move_early e small] at eq
    omega
  rw [P.bottom_move lo (Nat.le_of_not_lt small)] at eq
  have z : (W.row t).f j<W.length :=
    Nat.lt_trans ((P.old t ht).old _ ((P.old t ht).marked j
      (by simpa only [join_tab,sp_right ht,Wire.post_cut] using cut)).1) ht
  rw [←eq] at n
  exact False.elim (P.fresh _ z n)

theorem accessible_row (y : Nat) :
    move e i y < i ∨
    (move e i y < e.base.length ∧ e.base.grade (move e i y)<e.base.grade i) ∨
    e.base.length ≤ move e i y := by
  rcases P.split y with ⟨hi,eq⟩|⟨z,_,vb,lo,_,eq⟩|eq
  · left; omega
  · exact Or.inr (Or.inl (by rw [eq];exact ⟨vb,lo⟩))
  · right;right;omega

end Pairing
end ZWr
