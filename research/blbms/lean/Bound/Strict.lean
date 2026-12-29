import Bound.AllSeeds

/-!
The full reachable BLBMS v2 order is strictly below the proof-theoretic
ordinal of Π²₁-CA₀. The proof constructs a well-order in the interpreted
scope and uses history discharge. No ordinal comparison with an intermediate
notation is assumed.
-/

namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Space
set_option autoImplicit false

theorem uniform : Uniform := by
  intro M t D inst W K d G h n i v
  obtain ⟨g,z,R,m,y⟩ := setup t d h
  have k : Admits (ordinal K) :=
    ⟨(limit_iff K).mpr d.toWorking.is_limit,d.toWorking.omega_lt⟩
  obtain ⟨a,w,p,h',_,s,_⟩ := R.allSeeds m k y n
  rw [←_root_.BLBMS.Numeric.seedWord (world D t) v]
  exact R.member (.inl (R.ordinal.1 _ m _ w)) p (s.grade t)

#print axioms uniform

end GapStudy.ThreeSort.Local.Obj.BLBMS

namespace BLBMS
open Number
open GapStudy.ThreeSort.Local.Obj.BLBMS
set_option autoImplicit false

/-- Descent from every starting graph, with both expansion and proper prefixes. -/
theorem termination : AllSeeds := uniform.semantic.termination

/-- The domain consists of the actual reachable canonical graphs. -/
theorem wellOrder : IsWellOrder Term prior := wellOrderOf termination

/-- The order type of the whole standard system. -/
noncomputable def limit : Ordinal.{0} := limitOf wellOrder

/-- Strict upper bound using primitive-recursive presentations. -/
theorem limit_lt_pi21Primitive : limit < pi21Primitive := uniform.strict.1

/-- Strict upper bound using recursive presentations. -/
theorem limit_lt_pi21 : limit < pi21 := uniform.strict.2

#print axioms termination
#print axioms wellOrder
#print axioms limit_lt_pi21Primitive
#print axioms limit_lt_pi21
end BLBMS
