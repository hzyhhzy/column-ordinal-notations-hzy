import Interval.Sum
import Interval.Guard
/-! The bare final pointer to the initial column bounds multiplication on the right by omega. -/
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

theorem start_ne : start X≠Tree.empty := by simp [start,Tree.empty]
theorem binder_ne : binder w X≠Tree.empty := by simp [binder,cap,Tree.empty]
theorem binder_last : (binder w X).cols.getLast? ≠ some [] := by
  rw [binder,cap,Tree.cols,List.getLast?_concat];simp

theorem finite_product (u : IsStd (binder false X)) (n : Nat) :
    ht (start X)*(n:Ordinal)≤ht (start (tailBlock false X n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have g := IsStd.expand (n+1) u (binder_out u (n+1))
    have v : Guard false X := by simp [Guard]
    rw [tail_glue u v] at g ⊢
    rw [Nat.add_comm n 1,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    apply ((isNormal_add_right _).monotone ih).trans
    exact sum_le (A:=[]::X) (by simp) (IsStd.expand n u (binder_out u n)) g

theorem product (u : IsStd (binder false X)) :
    ht (start X)*ω ≤ ht (binder false X) := by
  apply (mul_le_iff_of_isSuccLimit isSuccLimit_omega0).mpr
  intro a h
  obtain ⟨n,rfl⟩ := lt_omega0.mp h
  exact (finite_product u n).trans (edge u binder_ne (binder_out u n)).2.le
#print axioms product

end

end BLBMS.Interval
