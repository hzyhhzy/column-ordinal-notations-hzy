import Interval.Power
import IBLPShift.Epsilon
/-! Appending two zero entries reaches at least the first epsilon number strictly above the old rank. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}

noncomputable section
open Ordinal
open scoped Ordinal
open BLBMS.Comparison
local instance : IsWellOrder BTBMS.Std BTBMS.Std.lt := bt_wellOrder
variable {a b c : Ordinal.{0}}

open OneY.PairPTO

theorem omega_fixed (u : IsStd (binder true X)) (g : Guard true X) :
    ω ^ ht (binder true X)=ht (binder true X) := by
  have s := (edge u binder_ne (binder_zero u)).1
  apply le_antisymm _ (isNormal_opow one_lt_omega0).strictMono.le_apply
  apply normal_le (isNormal_opow one_lt_omega0) u binder_ne binder_last
  intro n F h
  rw [binder_out u] at h
  cases h
  obtain ⟨t,r⟩ := edge u binder_ne (binder_out u (n+1))
  rw [tail_glue u g n] at t r
  exact (Ordinal.le_mul_right _ (pos s start_ne)).trans
    ((power s (IsStd.expand n u (binder_out u n)) t).trans r.le)

theorem epsilon_le (u : IsStd (binder true X)) (g : Guard true X) (h : a≤ht (start X)) :
    epsilonAbove a ≤ ht (binder true X) :=
  epsilonAbove_le (h.trans_lt (edge u binder_ne (binder_zero u)).2) (omega_fixed u g)
#print axioms epsilon_le

end

end BLBMS.Interval
