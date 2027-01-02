import Interval.Rank
/-! Limit comparison by a normal function, and addition from an unmarked translated suffix. -/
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

theorem normal_le {f : Ordinal.{0} → Ordinal.{0}} (l : Order.IsNormal f)
    (u : IsStd E) (e : E≠Tree.empty) (z : E.cols.getLast? ≠ some [])
    (h : ∀ n F, BTBMS.expand E n=some F → f (ht F) ≤ a) : f (ht E)≤a := by
  choose Y v using fun n => Option.isSome_iff_exists.mp (success u n)
  let g : Nat → Ordinal.{0} := fun n => ht (Y n)
  have b : BddAbove (Set.range g) := by
    refine ⟨ht E,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (edge u e (v n)).2.le
  have r : ht E ≤ ⨆ n, g n := by
    apply le_of_forall_lt
    intro j x
    obtain ⟨H,s,p,rfl⟩ := before u x
    obtain ⟨n,_,_,F,t,q⟩ := cofinal_bound s (std_inL u) p z
    rw [v] at t;cases t
    exact ((ht_mono s (edge u e (v n)).1).mpr q).trans_le (le_ciSup b n)
  apply (l.monotone r).trans
  rw [l.map_iSup b]
  exact ciSup_le fun n => h n (Y n) (v n)

theorem sum_le (d : 0<A.length) (u : IsStd E) (g : IsStd (glue false A E)) :
    ht (.node A)+ht E ≤ ht (glue false A E) := by
  revert g
  refine descent (R:=fun F => IsStd (glue false A F) →
    ht (.node A)+ht F ≤ ht (glue false A F)) ?_ u
  intro F s ih y
  by_cases e : F=Tree.empty
  · subst F
    rw [bottom s,add_zero,show glue false A Tree.empty=.node A by simp [Tree.empty,glue_node]]
  apply le_of_forall_lt
  intro a w
  obtain ⟨b,p,r⟩ := (Ordinal.lt_add_iff (pos s e).ne').mp w
  obtain ⟨H,t,q,rfl⟩ := before s p
  obtain ⟨n,G,j,k,_⟩ := cofinal t (std_inL s) q
  obtain ⟨v,i⟩ := edge s e j
  obtain ⟨l,m⟩ := edge y (glue_nonempty e) (transfer d s e y (by simp) j)
  apply r.trans_lt
  exact ((isNormal_add_right _).monotone ((ht_le t v).mpr k)).trans_lt
    ((ih G v i l).trans_lt m)
#print axioms sum_le

end

end BLBMS.Interval
