import Bound.Order
import OneYTruth.PairPTO.Presentation

namespace BLBMS

theorem prior_tri : Std.Trichotomous prior :=
  ⟨fun a b l k => ((path_total localLaw a b).resolve_left l).resolve_right k⟩

theorem wellOrderOf (t : AllSeeds) : IsWellOrder Term prior where
  wf := standard_wellFounded localLaw t
  toTrichotomous := prior_tri

/-- The order type is attached to the actual reachable normalized matrices.
A proof of their well-ordering is a separate argument. -/
noncomputable def limitOf (w : IsWellOrder Term prior) : Ordinal.{0} :=
  @Ordinal.type Term prior w

namespace Number
open OneY.PairPTO.Calibration
open scoped Classical

noncomputable def embedding : prior ↪r lt where
  toFun := code
  inj' := by
    intro a b h
    apply Subtype.ext
    simpa using congrArg state h
  map_rel_iff' := code_lt

theorem wellFounded_iff : WellFounded lt ↔ AllSeeds := by
  constructor
  · intro w n
    obtain ⟨i,h⟩ := state_onto (a:=start n) ⟨n,.here _⟩
    rw [← h]
    clear h n
    induction i using w.induction with
    | h i ih =>
      constructor
      intro a e
      obtain ⟨j,rfl⟩ := state_onto ((state_mem i).down e)
      exact ih j (.inl (e.decreases localLaw (state_mem i)))
  intro t
  let P := fun a => ∀ i, Below (state i) a → Acc lt i
  have step : ∀ a, InTree a → (∀ p b, perform a p = some b → P b) → P a := by
    intro a h ih
    have below : ∀ i, Less (state i) a → Acc lt i := by
      intro i e
      obtain ⟨p,c,f,v⟩ := cover_child h (state_mem i) e
      exact ih p c f i v
    intro i m
    rcases m with e|e
    · induction i using Nat.strongRecOn with
      | ind i ind =>
        constructor
        intro j l
        rcases l with d|⟨d,r⟩
        · exact below _ (e ▸ d)
        exact ind j r (d.trans e)
    exact below _ e
  exact ⟨fun i => tree_induction t P step (state_mem i) i (.inl rfl)⟩

theorem orderly (t : AllSeeds) : IsWellOrder ℕ lt where
  wf := wellFounded_iff.mpr t
  trichotomous x y h k := ((tri x y).resolve_left h).resolve_right k

theorem program_exists : ∃ c : Nat.Partrec.Code, NoSearch c ∧
    ∀ x y, c.eval (Nat.pair x y) = Part.some (if lt x y then 1 else 0) := by
  obtain ⟨c,n,e⟩ := compile_test (lt_pr.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair))
  exact ⟨c,n,fun x y => by simpa using e (Nat.pair x y)⟩

noncomputable def index := program_exists.choose
theorem noSearch : NoSearch index := program_exists.choose_spec.1

noncomputable def presentation (t : AllSeeds) : Presentation where
  index := index
  lt := lt
  computes := program_exists.choose_spec.2
  wo := orderly t

theorem limit_le (t : AllSeeds) :
    limitOf (wellOrderOf t) ≤ (presentation t).otp := by
  letI := orderly t
  letI := wellOrderOf t
  exact embedding.ordinal_type_le

#print axioms wellFounded_iff
#print axioms noSearch
#print axioms limit_le
end Number
end BLBMS
