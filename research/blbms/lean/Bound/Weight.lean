import Mathlib.SetTheory.Ordinal.Principal
import BLBMS.Palette
/-! Ordinal sums on initial segments of single columns. -/
namespace BLBMS
open Ordinal
noncomputable section
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y u n m : ℕ} {d : Bool}
variable {α β γ : Ordinal.{0}}

def charge (a : Graph) (n x : ℕ) : Ordinal.{0} := ω ^ ((n-color a x : ℕ) : Ordinal)

def weight (a : Graph) (n r : ℕ) : ℕ → Ordinal.{0}
  | 0 => 0
  | x+1 => if x ∈ heads a r then weight a n r x + charge a n x else weight a n r x

def ceiling (n : ℕ) : Ordinal.{0} := ω ^ ((n+1 : ℕ) : Ordinal)

theorem charge_pos (a : Graph) (n x : ℕ) : 0 < charge a n x := opow_pos _ omega0_pos

theorem charge_small (a : Graph) (n x : ℕ) : charge a n x < ceiling n := by
  apply (opow_lt_opow_iff_right one_lt_omega0).mpr
  exact Nat.cast_lt.mpr (by omega)

theorem weight_lt (a : Graph) (n r x : ℕ) : weight a n r x < ceiling n := by
  induction x with
  | zero => exact opow_pos _ omega0_pos
  | succ x ih =>
    rw [weight]
    split
    · exact isPrincipal_add_omega0_opow _ ih (charge_small a n x)
    exact ih

theorem weight_mono (a : Graph) (n r : ℕ) : Monotone (weight a n r) := by
  apply monotone_nat_of_le_succ
  intro x
  rw [weight]
  split
  · exact le_self_add
  exact le_rfl

theorem weight_step (h : x ∈ heads a r) (n : ℕ) :
    weight a n r (x+1) = weight a n r x + charge a n x := by rw [weight,if_pos h]

theorem weight_strict (h : y ∈ heads a r) (n : ℕ) (l : x ≤ y) :
    weight a n r x < weight a n r (y+1) := by
  rw [weight_step h]
  exact (weight_mono a n r l).trans_lt (lt_add_of_pos_right _ (charge_pos _ _ _))

theorem Same.weight_eq (s : Form a) (t : Form b) (p : Same a b m)
    (n r : ℕ) (h : x ≤ m) : weight b n r x = weight a n r x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    have l : x < m := h
    simp only [weight,←p.key.mem l,ih l.le,charge,p.color_eq s t l]


/-- Extending by one full principal block absorbs a proper partial block. -/
theorem weight_absorb (h : α < β + ω ^ γ) : α + ω ^ γ ≤ β + ω ^ γ := by
  rcases le_total α β with e|e
  · exact add_le_add_left e _
  have z := Ordinal.add_sub_cancel_of_le e
  have g : α - β < ω ^ γ := (add_lt_add_iff_left β).mp (z.trans_lt h)
  calc
    _ = (β + (α-β)) + ω ^ γ := by rw [z]
    _ ≤ β + ω ^ γ := by rw [add_assoc,add_omega0_opow g]

theorem weight_prior (h : α < β + charge a n y) (l : charge a n x < charge a n y) :
    α + charge a n x < β + charge a n y :=
  (add_lt_add_right l α).trans_le (weight_absorb h)

#print axioms weight_lt
#print axioms Same.weight_eq
#print axioms weight_prior
end
end BLBMS
