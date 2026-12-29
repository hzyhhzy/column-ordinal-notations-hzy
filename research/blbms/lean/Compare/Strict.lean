import Compare.Embedding
import Bound.Conclusions

/-! The complete BTBMS order embeds below a fixed BLBMS v2 term. No large-cardinal hypothesis is needed. -/
namespace BLBMS.Comparison
set_option autoImplicit false
noncomputable section

theorem facts : BasicFacts where
  all := fun _ h e n => ((standard_iff.mpr h).total e n).exists
  std := fun _ h => standard_iff.mpr h
  wf := BLBMS.wellOrder.wf

/-- The entire standard order from BTBMS.Statement. -/
theorem bt_wellOrder : IsWellOrder BTBMS.Std BTBMS.Std.lt where
  wf := (ScanRead.embedding facts).wellFounded facts.wf
  trichotomous _ _ h k := Subtype.ext (le_antisymm (le_of_not_gt k) (le_of_not_gt h))

def btLimit : Ordinal.{0} := @Ordinal.type _ BTBMS.Std.lt bt_wellOrder

def shell : Term := ScanRead.ceiling

def belowShell : BTBMS.Std.lt ↪r Subrel prior (fun x => prior x shell) :=
  RelEmbedding.codRestrict {x | prior x shell} (ScanRead.embedding facts) (ScanRead.below_ceiling facts)

/-- A stronger bound than the strict inequality, including its concrete witness. -/
theorem bt_le_shell : btLimit ≤ shell.value := by
  letI := bt_wellOrder
  letI := BLBMS.wellOrder
  change Ordinal.type BTBMS.Std.lt ≤ Ordinal.type (Subrel prior (fun x => prior x shell))
  exact Ordinal.type_le_iff'.mpr ⟨belowShell⟩

theorem bt_lt_bl : btLimit < BLBMS.limit := bt_le_shell.trans_lt shell.value_lt_limit

theorem bt_lt_pi21 : btLimit < Number.pi21 := bt_lt_bl.trans limit_lt_pi21

#print axioms bt_wellOrder
#print axioms belowShell
#print axioms bt_le_shell
#print axioms bt_lt_bl
#print axioms bt_lt_pi21
end
end BLBMS.Comparison
