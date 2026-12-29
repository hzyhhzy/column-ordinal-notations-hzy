import Bound

/-! A canonical primitive recursive copy, one point per normalized term.
The point is the smallest natural number decoding to this term. -/
namespace BLBMS.Number
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open scoped Classical
set_option autoImplicit false
noncomputable section


def First (i : ℕ) : Prop := ∀ j < i, state j≠state i

theorem first_pr : PrimrecPred First := by
  have h : PrimrecRel (fun x y => state x≠state y) :=
    (Primrec.eq.comp (state_pr.comp Primrec.fst) (state_pr.comp Primrec.snd)).not
  exact h.forall_lt.comp Primrec.id Primrec.id

abbrev Canonical := {i : ℕ // First i}

def representative (p : Term) : Canonical :=
  ⟨Nat.find (state_onto p.property.tree),fun _ u e =>
    Nat.find_min (state_onto p.property.tree) u (e.trans (Nat.find_spec (state_onto p.property.tree)))⟩

def term (i : Canonical) : Term :=
  ⟨state i.val,standard_iff.mpr (state_mem i.val)⟩

theorem min_state (p : Term) : state (representative p).val=p.val := Nat.find_spec (state_onto p.property.tree)

theorem unique_state (i j : Canonical) (e : state i.val=state j.val) : i=j := by
  apply Subtype.ext
  exact Nat.le_antisymm (Nat.le_of_not_lt fun v => i.property _ v e.symm)
    (Nat.le_of_not_lt fun v => j.property _ v e)

abbrev earlierCode (x y : Canonical) := lt x.val y.val

def codes : earlierCode ≃r prior where
  toFun := term
  invFun := representative
  left_inv x := unique_state _ _ (min_state (term x))
  right_inv x := Subtype.ext (min_state x)
  map_rel_iff' := by
    intro x y
    exact ⟨Or.inl,fun v => v.resolve_right fun e =>
      (Nat.ne_of_lt e.2) (congrArg Subtype.val (unique_state x y e.1))⟩

theorem canonical_order : IsWellOrder Canonical earlierCode := by
  letI := orderly termination
  exact inferInstanceAs (IsWellOrder Canonical (Subrel lt First))

theorem canonical_type : @Ordinal.type _ earlierCode canonical_order = limit := by
  letI := canonical_order
  letI := wellOrder
  exact Ordinal.type_eq.mpr ⟨codes⟩

theorem compare_test : Primitive.Decision index lt := ⟨noSearch,program_exists.choose_spec.2⟩

theorem domain_test : ∃ c, Primitive.Decision c (fun x (_ : ℕ) => First x) :=
  Primitive.decision_exists (first_pr.comp Primrec.fst)

def canonical : Primitive.Presented where
  domain := First
  relation := lt
  domain_pr := first_pr
  relation_pr := lt_pr
  domain_code := domain_test.choose
  relation_code := index
  domain_test := domain_test.choose_spec
  relation_test := compare_test
  well := canonical_order

theorem exact_type : canonical.otp = limit := canonical_type

#print axioms first_pr
#print axioms codes
#print axioms exact_type
end
end BLBMS.Number
