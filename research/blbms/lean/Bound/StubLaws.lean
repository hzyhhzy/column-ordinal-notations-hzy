import Bound.EarlierLaws
import BLBMS.Stub
/-! The prefix and active pointers after clearing the terminal star. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false


theorem stubData (A : World) :
    ∀ ⦃p x : A.N⦄, ok A p → starEnd A p x →
      ok A (stub A p x) ∧ bare A (stub A p x) x ∧
      previous A (stub A p x) (priorTo A p x) (slotE A x) ∧ word A (strip A p x)=word A p := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p x  g w
  have d : (total Frame p).AtHead x := ⟨g.2,w.2.1,w.1⟩
  exact ⟨d.bare.1,d.bare.2,d.before_stub,congrArg _ d.drop.2.2⟩

theorem stubLive (A : World) :
    ∀ ⦃p x e : A.N⦄, ok A p → starEnd A p x →
      live A (stub A p x) e → live A p e := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p x e g w
  have d : (total Frame p).AtHead x := ⟨g.2,w.2.1,w.1⟩
  exact fun l => ⟨l.1,d.from_stub l.2⟩

theorem stubOrder (A : World) :
    ∀ ⦃p x e u : A.N⦄, ok A p → starEnd A p x →
      live A (stub A p x) e → live A (stub A p x) u →
      precedes A (stub A p x) e u → precedes A p e u := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p x e u g w
  have d : (total Frame p).AtHead x := ⟨g.2,w.2.1,w.1⟩
  exact fun m l => d.order_stub m.2 l.2

theorem stubSite (A : World) :
    ∀ ⦃p x i : A.N⦄, ok A p → starEnd A p x →
      live A (stub A p x) (slotE A i) → siteOf A p i=siteOf A (stub A p x) i := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p x i g w
  have d : (total Frame p).AtHead x := ⟨g.2,w.2.1,w.1⟩
  exact fun l => d.clipped.site_eq l.2.2

theorem stubPointer (A : World) :
    ∀ ⦃p x i : A.N⦄, ok A p → starEnd A p x →
      isHead A (stub A p x) i → isHead A p i ∧
      ownerOf A p i=ownerOf A (stub A p x) i ∧
      parentOf A p i=parentOf A (stub A p x) i ∧
      destOf A p i=destOf A (stub A p x) i ∧
      (markedAt A (stub A p x) i → markedAt A p i) ∧
      (inside A (stub A p x) i → inside A p i) := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p x i g w
  have d : (total Frame p).AtHead x := ⟨g.2,w.2.1,w.1⟩
  intro i'
  have u := i'.bound
  exact ⟨d.clipped.symm.head u i',d.clipped.own u,d.clipped.root u,d.clipped.goal u,
    d.clipped.weak u,d.entry_stub⟩

theorem stubPartner (A : World) :
    ∀ ⦃p x r i t j : A.N⦄, ok A p → starEnd A p x →
      headsAt A (stub A p x) r i → stars A (stub A p x) i t j →
      headsAt A p r i ∧ stars A p i t j := by
  model_fact A
  simp only [std_graph,total_encode,true_and,and_true]
  intro p x r i t j g w
  have d : (total Frame p).AtHead x := ⟨g.2,w.2.1,w.1⟩
  exact fun l h => ⟨(d.clipped.mem (head_within l).bound).mpr l,d.clipped.liftStar h⟩



#print axioms stubPartner

end
end BLBMS.Numeric
