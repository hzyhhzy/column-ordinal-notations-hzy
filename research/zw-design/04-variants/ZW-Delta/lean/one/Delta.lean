import DeltaDescent
import DeltaFresh
namespace ZWDelta

def via (k : Nat) (u : List Nat) := digits (u.foldl fs (S k))
example : via 4 [3,1,3] = [1,2,3,3,3,1,3,3,1,3,5,1,3,7] := by decide
example : via 4 [3,4,2] = [1,2,3,3,3,2,3,4,4,3,6,4,3,8] := by decide
example : via 5 [4,3,1,2] = [1,2,3,4,4,4,4,3,3,1,4,4,4,3,3,1,4,7,7,3,5] := by decide

example : via 5 [4,1,1,1,1,1,2] = [1,2,3,4,4,4,4,1,4,4,1,4,4,4,4,4,1,4,7,4,4,4] := by decide

example : via 4 [2,2,2] = [1,2,3,3,2,2,2] := by decide
example : via 4 [2,2,5] = [1,2,3,3,2,2,2,2,2,2] := by decide

#print axioms ZWDelta.good_top
#print axioms ZWDelta.supply_lt
#print axioms ZWDelta.fs_start
#print axioms ZWDelta.standard_iff
#print axioms ZWDelta.display_unique
#print axioms ZWDelta.fs_strict
#print axioms ZWDelta.exact_descent
#print axioms ZWDelta.wellFounded
#print axioms ZWDelta.no_infinite_chain
#print axioms ZWDelta.fresh_extend
#print axioms ZWDelta.fresh_double
#print axioms ZWDelta.fresh_digits
#print axioms ZWDelta.seed_double
#print axioms ZWDelta.fresh_repeat
#print axioms ZWDelta.omega_multiples
end ZWDelta
