import Interval.Epsilon
import Interval.Chain
import IBLPShift.Tower
/-! All finite iterations of epsilon-above are witnessed below a single reachable term. -/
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

open OneY.PairPTO OmegaY.PTO.Gap.Original

theorem links_std (u : IsStd (chain X)) (n : Nat) :
    IsStd (binder true (links X n)) := by
  rw [←link_binder];exact IsStd.expand n u (chain_out u n)

theorem links_ge (u : IsStd (chain X)) (g : Guard true X) (h : a≤ht (start X)) (n : Nat) :
    epsilonAbove^[n] a ≤ ht (start (links X n)) := by
  induction n with
  | zero => rw [links_zero];exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',link_binder]
    exact epsilon_le (links_std u n) (link_guard g n) ih

theorem limit_le (u : IsStd (chain X)) (g : Guard true X) (h : a≤ht (start X)) :
    nextLimit a ≤ ht (chain X) := by
  apply Ordinal.iSup_le_iff.mpr
  intro n
  apply (links_ge u g h n).trans
  have b := links_std u n
  have c := (edge u chain_ne (chain_out u n)).2
  rw [link_binder] at c
  exact ((edge b binder_ne (binder_zero b)).2.trans c).le

theorem limit_lt (u : IsStd (chain X)) (g : Guard true X) (h : a≤ht (start X)) :
    nextLimit a < btLimit := (limit_le u g h).trans_lt (ht_lt u)
#print axioms limit_lt

end

end BLBMS.Interval
