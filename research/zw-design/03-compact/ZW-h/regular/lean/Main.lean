import Size

open ZWr

/- Executable checks.  The second path reaches a table with one native
and two displaced rows, and the third uses the new cut at position 4. -/
private def runFrom (h : Nat) (ns : List Nat) := digits (ns.foldl fs (S h))
#guard runFrom 6 [2,2,3,1,2] == [1,2,3,4,5,5,4,3,3,1,5,4,3,3,1,5,4,3,3]
#guard runFrom 4 [3,1,1,4,1] == [1,2,3,3,3,1,3,2,2,2,1,3,3,3,2,2,2]
#guard runFrom 4 [3,1,1,4,1,1] ==
  [1,2,3,3,3,1,3,2,2,2,1,3,3,3,2,2,1,3,3,3,2,2,3,3,3,2,2,2]

#print axioms ZWr.legal_branch
#print axioms ZWr.Pairing.no_new_top
#print axioms ZWr.Pairing.bottom
#print axioms ZWr.profile_at
#print axioms ZWr.sound
#print axioms ZWr.child_fixed_batch
#print axioms ZWr.child_accessible
#print axioms ZWr.standard_iff
#print axioms ZWr.display_unique
#print axioms ZWr.wellFounded
#print axioms ZWr.no_infinite_chain
#print axioms ZWr.lex_irrefl
#print axioms ZWr.lex_trans
#print axioms ZWr.comparable
#print axioms ZWr.exact_descent
#print axioms ZWr.fs_strict
#print axioms ZWr.fs_start
#print axioms ZWr.fs_len
#print axioms ZWr.Standard.bound
#print axioms ZWr.linear
