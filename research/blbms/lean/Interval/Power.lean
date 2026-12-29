import Interval.Product
/-! A marked suffix implements the ordinal function x ↦ a · ω^x as a lower bound. -/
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

abbrev join (X : List Column) := glue true ([]::X)

theorem join_del (h : E.cols.getLast?=some []) :
    ∃ Y, join X E=binder false Y ∧ join X (.node E.cols.dropLast)=start Y := by
  obtain ⟨L,g⟩ := List.getLast?_eq_some_iff.mp h
  refine ⟨X++L.map (row true (X.length+1)),?_,?_⟩
  · simp [join,glue,g,binder,cap,pad,zeroHead]
  rw [g,List.dropLast_concat,join,glue_node];rfl

theorem power (s : IsStd (start X)) (u : IsStd E) (v : IsStd (join X E)) :
    ht (start X)*ω^ht E ≤ ht (join X E) := by
  revert v
  refine descent (R:=fun F => IsStd (join X F) →
    ht (start X)*ω^ht F ≤ ht (join X F)) ?_ u
  intro F t ih y
  by_cases e : F=Tree.empty
  · subst F
    rw [bottom t,opow_zero,mul_one,show join X Tree.empty=start X by simp [join,glue_node,Tree.empty,start]]
  by_cases h : F.cols.getLast?=some []
  · obtain ⟨Y,k,l⟩ := join_del (X:=X) h
    obtain ⟨a,r⟩ := rank_prev t h
    rw [k] at y ⊢
    have f := (edge y binder_ne (binder_zero y)).1
    have g := ih _ a (by rw [r];exact Order.lt_succ _) (l.symm ▸ f)
    rw [l] at g
    rw [r,opow_succ,←mul_assoc]
    exact (mul_le_mul_left g _).trans (product y)
  apply normal_le ((isNormal_mul_right (pos s start_ne)).comp
    (isNormal_opow one_lt_omega0)) t e h
  intro n H a
  obtain ⟨j,k⟩ := edge t e a
  have q := transfer (A:=[]::X) (w:=true) (by simp) t e y (fun _ => h) a
  obtain ⟨l,r⟩ := edge y (glue_nonempty e) q
  exact (ih _ j k l).trans r.le
#print axioms power

end

end BLBMS.Interval
