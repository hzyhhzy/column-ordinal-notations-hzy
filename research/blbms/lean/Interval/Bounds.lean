import Interval.Digits
import Interval.Limit
import Interval.Marker
/-! A concrete common iBLP lower bound, above the limit of weak omega-Y whenever its two-sided calibration is used. -/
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

open IBLP.Shift IBLP.WF030 OneY.PairPTO OmegaY.PTO.Gap.Original

theorem lower_rank : R lower=nextLimit (R address) := by
  have e : lower=peak address := by
    change lower=peak (ones 3)
    rw [J_eq,lower_eq];rfl
  have p := lower_path
  rw [e] at p ⊢
  exact peak_type p (by change 0<(ones 3).length;rw [J_eq];decide)

theorem strict_gain : R address<R lower := by
  rw [lower_rank]
  exact Ordinal.lt_iSup_iff.mpr ⟨1,epsilonAbove_lt _⟩

theorem next_omega : nextLimit OmegaY.PTO.omegaType ≤ ht (chain stem) :=
  limit_le witness stem_guard omega_height.le

theorem lower_witness : R lower ≤ ht (chain stem) := by
  rw [lower_rank]
  exact limit_le witness stem_guard small_lower

theorem lower_bt : R lower < btLimit := lower_witness.trans_lt (ht_lt witness)
theorem lower_bl : R lower < BLBMS.limit := lower_bt.trans bt_lt_bl

theorem interval :
    R address<R lower ∧ R lower < btLimit ∧ btLimit < BLBMS.limit ∧ BLBMS.limit < R Placement.row :=
  ⟨strict_gain,lower_bt,bt_lt_bl,Placement.upper⟩

theorem keys_interval :
    IBLP.keys address<IBLP.keys lower ∧ IBLP.keys lower<IBLP.keys btPoint ∧
    IBLP.keys btPoint<IBLP.keys Placement.point ∧ IBLP.keys Placement.point<IBLP.keys Placement.row :=
  ⟨between_keys addressPath lower_path strict_gain,between_keys lower_path btPath
      (by rw [btRank];exact lower_bt),address_chain.2⟩

open IBLP in
theorem below03011 : R lower < R (fromLimit 0 [3,0,1,1]) := by
  have g := (sound030.next 1).next 1
  have e : op (op D 1) 1≠[] := by cbv;intro e;cases e
  have a := step_lt g (Y:=op (op (op D 1) 1) 2) ⟨e,2,rfl⟩
  have s := g.next 2
  have p : IBLP.Path (op (op (op D 1) 1) 2) lower :=
    s.paths.mp ⟨[0,0,0,1,1,1,1,1,1,1,1,1,1,2,0,0,0,1],rfl⟩
  refine lt_of_le_of_lt ?_ a
  rcases pathCases p with h|h
  · exact le_of_eq (by rw [h])
  exact (des_lt s h).le

#print axioms below03011
#print axioms next_omega
#print axioms lower_witness
#print axioms interval
#print axioms keys_interval

end

end BLBMS.Interval
