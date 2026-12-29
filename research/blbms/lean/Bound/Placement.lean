import Bound.Conclusions
import ZThree.Equality

/-! Only this separate endpoint converts the direct upper bound to iBLP. -/
namespace BLBMS.Placement
open IBLP IBLP.Shift IBLP.WF030
open GapStudy.Joint
set_option autoImplicit false
noncomputable section

/-- 0302 in the unshifted iBLP convention. -/
abbrev row := op D 2

theorem rowPath : IBLP.Path D row := IBLP.Shift.TR.seed_path 0

theorem calibration : Number.pi21 = R row := (pi2_ca 0).2

theorem upper : BLBMS.limit < R row := limit_lt_pi21.trans_eq calibration

theorem pivot_pos : 0 < (active row).pivot := by
  obtain ⟨q,_,l,h⟩ := child_witness 0 0
  change R row.dropLast < q.otp at l
  change q.otp < R row at h
  apply Nat.pos_of_ne_zero
  intro z
  have ne : row ≠ [] := by
    intro E
    rw [E] at h l
    exact (lt_irrefl _) (l.trans h)
  rw [succ_eq (sound030.next 2) ne z] at h
  exact l.not_ge (Order.lt_succ_iff.mp h)

theorem bounded_child : ∃ n : ℕ, BLBMS.limit < R (op row (n+2)) := by
  have h := upper
  rw [expand_lim (sound030.next 2) pivot_pos] at h
  exact Ordinal.lt_iSup_iff.mp h

theorem exact_point : ∃! q : Beneath row, R q.val = BLBMS.limit :=
  (below_exact rowPath).mpr upper

/-- Implicit specification, with no assertion of a short explicit diagram. -/
def point : Diagram := exact_point.exists.choose.val

theorem pointPath : IBLP.Path D point := below_path rowPath exact_point.exists.choose

theorem pointRank : R point = BLBMS.limit := exact_point.exists.choose_spec

theorem pointKeys : keys point < keys row := exact_point.exists.choose.property.2

theorem point_order :
    @Ordinal.type _ (priorTo point) (order_below pointPath) = BLBMS.limit :=
  (strict_rank pointPath).trans pointRank

theorem cut_equivalence : Nonempty (prior ≃r priorTo point) := by
  letI := wellOrder
  letI := order_below pointPath
  exact Ordinal.type_eq.mp point_order.symm

#print axioms upper
#print axioms bounded_child
#print axioms exact_point
#print axioms point_order
#print axioms cut_equivalence
end
end BLBMS.Placement
