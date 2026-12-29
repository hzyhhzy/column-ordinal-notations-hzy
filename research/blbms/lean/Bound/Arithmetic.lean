import Bound.Nodes
import IBLPHistory.Guard
import ZThree.ArithMacros
import ThreeSort.Standard

/-! Transfer of the two finite cover facts. They have no set parameters.
The third-order theory enters through the induction statement, not
through the semantics of BLBMS or a calibration by another notation. -/
namespace BLBMS.Number
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open scoped Classical

theorem roots (A : World) : ∀ i, ∃ n x, A.pred initIndex n x ∧ A.pred underIndex i x := by
  apply transfer (P:=fun A => ∀ i, ∃ n x, A.pred initIndex n x ∧ A.pred underIndex i x)
  · arith_form
  change ∀ i, ∃ n x, standard initIndex n x ∧ standard underIndex i x
  rw [std_init,std_under]
  exact base_cover

theorem follow (A : World) : ∀ i x y, A.pred edgeIndex x y →
    A.pred underIndex i y → A.pred underIndex i x := by
  apply transfer (P:=fun A => ∀ i x y, A.pred edgeIndex x y →
    A.pred underIndex i y → A.pred underIndex i x)
  · arith_form
  change ∀ i x y, standard edgeIndex x y → standard underIndex i y → standard underIndex i x
  rw [std_edge,std_under]
  exact fun _ _ _ => under_back

def supported (A : World) (x q : A.N) :=
  ∃ y, A.pred edgeIndex x y ∧ A.pred underIndex q y

theorem fork (A : World) : ∀ q x, A.pred underIndex q x →
    supported A x q ∨
      ∀ j, A.pred (indexOf index) j q → supported A x j ∨
        A.pred lessIndex j q ∧ A.pred underIndex j x := by
  apply transfer (P:=fun A => ∀ q x, A.pred underIndex q x →
    supported A x q ∨ ∀ j, A.pred (indexOf index) j q → supported A x j ∨
      A.pred lessIndex j q ∧ A.pred underIndex j x)
  · unfold supported
    arith_form
  change ∀ q x, standard underIndex q x →
    (∃ y, standard edgeIndex x y ∧ standard underIndex q y) ∨
    ∀ j, standard (indexOf index) j q → (∃ y, standard edgeIndex x y ∧ standard underIndex j y) ∨
      standard lessIndex j q ∧ standard underIndex j x
  rw [std_under,std_edge,standard_less,standard_lt]
  exact step_cover

def Semantic : Prop :=
  ∀ M : ThreeSort.Model, Numeric M → LevelCA M 1 → History.TrueArithmetic M →
    Induct (Arithmetic.Reals M) (M.pred (indexOf index))

theorem ordinary_truth : History.TrueArithmetic ordinary := by
  intro p h ρ η _
  exact (p.forget_real h.1 standard (Reals ordinary) (fun _ => False) ρ η).mpr (h.2 ρ)

theorem Semantic.termination (p : Semantic) : AllSeeds := by
  have h := p ordinary all_arithmetic (equal_models.mp all_ca 0) ordinary_truth
  change Induct (Reals ordinary) (standard (indexOf index)) at h
  rw [standard_lt] at h
  apply wellFounded_iff.mp
  exact ⟨h _ (all_reals (Acc lt)) (fun i t => Acc.intro i t)⟩

noncomputable def pi21 := Fragments.size convention (Tagged.T 1)
noncomputable def pi21Primitive := Fragments.size Primitive.reading (Tagged.T 1)

theorem Semantic.above (p : Semantic) :
    ∃ Q : Primitive.Presented, Fragments.proven Primitive.reading (Tagged.T 1) Q ∧
      limitOf (wellOrderOf p.termination) < Q.otp := by
  obtain ⟨Q,h,l⟩ := History.discharge (r:=1) (A:=presentation p.termination) noSearch p
  exact ⟨Q,h,lt_of_le_of_lt (limit_le p.termination) l⟩

theorem Semantic.strict (p : Semantic) :
    limitOf (wellOrderOf p.termination) < pi21Primitive ∧
    limitOf (wellOrderOf p.termination) < pi21 := by
  obtain ⟨Q,h,l⟩ := p.above
  have u : limitOf (wellOrderOf p.termination) < pi21Primitive :=
    l.trans_le (Fragments.instance_le Primitive.reading (q:=Q) h)
  exact ⟨u,u.trans_le (Primitive.below_recursive _)⟩

#print axioms roots
#print axioms fork
#print axioms Semantic.strict
end BLBMS.Number
