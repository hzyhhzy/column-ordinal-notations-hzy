import Certificate.Canonical
import ZThree.CutSpectrum

/-! A derivable presentation of the exact limit by cutting the
strict overestimate. This uses the general cut theorem alone. -/
namespace BLBMS.Number
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open scoped Classical
set_option autoImplicit false
noncomputable section


def realizes (q : Primitive.Presented) : Prop :=
  Nonempty (prior ≃r (fun x y : {x // q.domain x} => q.relation x.val y.val))

theorem realizes_iff (q : Primitive.Presented) : realizes q ↔ q.otp=limit := by
  letI := q.well
  letI := wellOrder
  exact Ordinal.type_eq.symm.trans eq_comm

open Fragments in
theorem exact_cut :
    ∃ (q : Primitive.Presented) (i : ℕ),
      proven Primitive.reading (Tagged.T 1) q ∧ limit < q.otp ∧
      proven Primitive.reading (Tagged.T 1) (q.cut i) ∧
      (q.cut i).otp=limit ∧ realizes (q.cut i) := by
  obtain ⟨q,h,w⟩ := GapStudy.ThreeSort.Local.Obj.BLBMS.uniform.semantic.above
  obtain ⟨i,d,e⟩ := Primitive.cut_exact (Tagged.mono (Nat.zero_le 1)) h w
  exact ⟨q,i,h,w,d,e,(realizes_iff _).mpr e⟩

theorem exact_provable :
    ∃ q : Primitive.Presented, Fragments.proven Primitive.reading (Tagged.T 1) q ∧
      q.otp=limit ∧ realizes q := by
  obtain ⟨q,i,_,_,h,u,v⟩ := exact_cut
  exact ⟨q.cut i,h,u,v⟩

#print axioms exact_cut
#print axioms exact_provable
end
end BLBMS.Number
