import Bound.Series
import BLBMS.SeedSparse
/-! Arithmetic of all initial readings, including the closed base case. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

open BLBMS.Number (edge edgeIndex initIndex initial)

theorem topCode : Primrec Seed.top :=
  Rule.BLBMS.Frame.mk PR.seed_pr
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))
    (Primrec.beq.comp Primrec.id (Primrec.const 0))

abbrev seedFrame (A : World) (n : A.N) := readF topCode A n

@[std_graph] theorem seedFrame_std (i : ℕ) :
    seedFrame genuine i=encode (Seed.top i) := evalF topCode i

abbrev Sparse (A : World) (p : A.N) :=
  (∀ i, live A p (slotE A i) → ∀ e, live A p e → precedes A p e (slotE A i) →
    e=startE A (siteOf A p i) ∨ precedes A p e (startE A (siteOf A p i))) ∧
  ∀ i, isHead A p i → ¬markedAt A p i ∧ ∀ j, headsAt A p (ownerOf A p i) j → j=i

theorem seedSparse (A : World) : ∀ n, Sparse A (seedFrame A n) := by
  model_fact A
  simp only [Sparse,std_graph,total_encode,true_and,and_true]
  intro n
  constructor
  · intro i t e v k
    exact (Seed.early t v.2 k).imp_left (fun l => v.1.symm.trans (congrArg _ l))
  exact fun i j => ⟨Seed.no_star j.bound,fun _ w => Seed.solitary j w⟩

theorem seedWord (A : World) :
    ∀ ⦃n i : A.N⦄, A.pred initIndex n i → word A (seedFrame A n) = i := by
  model_fact A
  simp only [std_graph,Number.std_init,total_encode,true_and,and_true]
  intro n i t
  exact (congrArg _ (start_eq_canon n).symm).trans t

abbrev NextSlot (A : World) (p q : A.N) :=
  emptyEnd A q ∧ (∃ i, previous A p q (slotE A i)) ∧
    (shut A p ∨ ∃ i, bare A p i)

theorem seedZero (A : World) :
    ∃ q, NextSlot A (seedFrame A A.raw.zero) q ∧
      ∀ i, live A q i → i=startE A (tip A q) := by
  model_fact A
  refine ⟨encode (Seed.top 0).reopen,?_⟩
  simp only [NextSlot,std_graph,total_encode,true_and,and_true]
  have v : (Seed.top 0).reopen.Blank := ⟨rfl,rfl,rfl⟩
  refine ⟨⟨v,⟨_,(Seed.good 0).closed rfl⟩,.inl rfl⟩,?_⟩
  intro i k
  exact k.1.symm.trans (congrArg _ (v.first (Seed.good 0).reopen rfl k.2))

theorem seedSucc (A : World) :
    ∀ n, ∃ q, NextSlot A (seedFrame A (A.raw.S n)) q ∧
      previous A q (seedFrame A n) (startE A (tip A q)) := by
  model_fact A
  intro n
  refine ⟨encode (Seed.opened n),?_⟩
  simp only [NextSlot,std_graph,total_encode,true_and,and_true]
  exact ⟨⟨Seed.blank n,⟨_,Seed.toBlank n⟩,.inr ⟨_,Seed.topBare n⟩⟩,Seed.fromTop n⟩

#print axioms seedSparse
#print axioms seedWord
#print axioms seedZero
#print axioms seedSucc

end
end BLBMS.Numeric
