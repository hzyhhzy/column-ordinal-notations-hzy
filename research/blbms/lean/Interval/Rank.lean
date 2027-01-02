import Interval.Transfer
import Compare.Strict
/-! Ranks of the standard terms and a well-founded induction principle on their underlying forests. -/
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

open Classical in
def ht (E : Forest) : Ordinal.{0} :=
  if u : IsStd E then typein BTBMS.Std.lt ⟨E,u⟩ else 0

theorem ht_eq (u : IsStd E) : ht E=typein BTBMS.Std.lt ⟨E,u⟩ := dif_pos u
theorem ht_lt (u : IsStd E) : ht E<btLimit := by
  rw [ht_eq u];exact typein_lt_type _ _

theorem ht_mono (u : IsStd E) (v : IsStd F) : ht E<ht F ↔ E<F := by
  rw [ht_eq u,ht_eq v]
  exact typein_lt_typein BTBMS.Std.lt (a:=⟨E,u⟩) (b:=⟨F,v⟩)

theorem ht_le (u : IsStd E) (v : IsStd F) : ht E≤ht F ↔ E≤F :=
  le_iff_le_iff_lt_iff_lt.mpr (ht_mono v u)

theorem before (v : IsStd E) (h : a<ht E) : ∃ F, IsStd F ∧ F<E ∧ ht F=a := by
  obtain ⟨⟨F,u⟩,f⟩ := typein_surj BTBMS.Std.lt (h.trans (ht_lt v))
  have r : ht F=a := (ht_eq u).trans f
  exact ⟨F,u,(ht_mono u v).mp (r ▸ h),r⟩

theorem edge (u : IsStd E) (e : E≠Tree.empty) (f : BTBMS.expand E n=some F) :
    IsStd F ∧ ht F<ht E := by
  have v := IsStd.expand n u f
  exact ⟨v,(ht_mono v u).mpr (expand_lt e (std_inL u).1 (std_inL u).2.1 f)⟩

theorem pos (u : IsStd E) (e : E≠Tree.empty) : 0<ht E := by
  obtain ⟨F,f⟩ := Option.isSome_iff_exists.mp (success u 0)
  exact (bot_le).trans_lt (edge u e f).2

theorem bottom (u : IsStd Tree.empty) : ht Tree.empty=0 := by
  by_contra h
  obtain ⟨H,_,v,_⟩ := before u (lt_of_le_of_ne (bot_le) (Ne.symm h))
  exact v.not_ge (empty_le_forest H)

theorem descent {R : Forest → Prop}
    (step : ∀ X : Forest, IsStd X → (∀ Y : Forest, IsStd Y → ht Y<ht X → R Y) → R X)
    (v : IsStd E) : R E := by
  exact bt_wellOrder.wf.induction (C:=fun x => R x.val) ⟨E,v⟩ fun x ih =>
    step x.val x.property fun Y u l => ih ⟨Y,u⟩ ((ht_mono u x.property).mp l)

theorem rank_prev (u : IsStd E) (v : E.cols.getLast?=some []) :
    IsStd (.node E.cols.dropLast) ∧ ht E=Order.succ (ht (.node E.cols.dropLast)) := by
  have l : E≠Tree.empty := by rintro rfl;cases v
  have z := expand_deletion ((stepKind_deletion_iff E).mpr v)
  obtain ⟨s,j⟩ := edge u l (z 0)
  refine ⟨s,le_antisymm (le_of_forall_lt ?_) (Order.succ_le_iff.mpr j)⟩
  intro a h
  obtain ⟨H,k,w,rfl⟩ := before u h
  obtain ⟨n,G,f,r,_⟩ := cofinal k (std_inL u) w
  rw [z] at f;cases f
  exact Order.lt_succ_iff.mpr ((ht_le k s).mpr r)
#print axioms rank_prev

end

end BLBMS.Interval
