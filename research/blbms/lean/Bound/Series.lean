import Bound.FeedLaw
/-! A finite list of arithmetic witnesses, used only for successful expansions. -/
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

@[std_graph] theorem zero_model :
    OneY.PairPTO.ACA.Raw.standardModel.zero = (0 : ℕ) := rfl
@[std_graph] theorem succ_model (i : ℕ) :
    OneY.PairPTO.ACA.Raw.standardModel.S i = Nat.succ i := rfl

def stageFn (z : ℕ × ℕ) := lookup (total (List ℕ) z.1) z.2

theorem stageCode : Primrec stageFn := by
  unfold stageFn
  express

abbrev stage (A : World) (w i : A.N) := readF stageCode A (A.raw.pair w i)

@[std_graph] theorem stage_std (w i : ℕ) :
    stage genuine w i=lookup (total (List ℕ) w) i := evalNat stageCode (w,i)

abbrev Series (A : World) (R : A.N → A.N → Prop) (p q : A.N) :=
  ∃ w k, stage A w A.raw.zero=p ∧ stage A w k=q ∧
    ∀ i, A.pred lessIndex i k → R (stage A w i) (stage A w (A.raw.S i))

theorem series_zero {R : ℕ → ℕ → Prop} (p : ℕ) : Series genuine R p p := by
  refine ⟨encode ([p] : List ℕ),0,?_⟩
  simp only [std_graph,total_encode]
  exact ⟨rfl,rfl,fun _ l => False.elim (Nat.not_lt_zero _ l)⟩

theorem series_more {R : ℕ → ℕ → Prop} {p q r : ℕ} (s : Series genuine R p q)
    (h : R q r) : Series genuine R p r := by
  unfold Series at s ⊢
  simp only [std_graph,total_encode] at s ⊢
  obtain ⟨w,k,h₀,h₁,e⟩ := s
  let f := fun i => if i < k+1 then lookup (total (List ℕ) w) i else r
  refine ⟨encode (tabulate (k+2) f),k+1,?_⟩
  simp only [total_encode]
  rw [table_eq (by omega : 0<k+2),table_eq (by omega : k+1<k+2)]
  refine ⟨by simp [f,h₀],by simp [f],?_⟩
  intro i l
  rw [table_eq (by omega : i<k+2),table_eq (by omega : i.succ<k+2)]
  dsimp only [f]
  rw [if_pos l]
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|t
  · rw [if_neg (Nat.lt_irrefl _),h₁]; exact h
  rw [if_pos (Nat.succ_lt_succ t)]
  exact e i t

@[std_graph] theorem edge_std (x y : ℕ) :
    genuine.pred edgeIndex x y ↔ edge x y := by
  change OneY.PairPTO.ACA.standard edgeIndex x y ↔ _
  rw [Number.std_edge]

@[std_graph] theorem init_std (x y : ℕ) :
    genuine.pred initIndex x y ↔ initial x y := by
  change OneY.PairPTO.ACA.standard initIndex x y ↔ _
  rw [Number.std_init]

#print axioms series_more

end
end BLBMS.Numeric
