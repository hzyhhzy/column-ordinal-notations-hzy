import Certificate.Exact
import Certificate.Named

/-!
Two ways of making the presentation explicit in the conclusion.
The canonical copy keeps precisely the least code for each term.
The second statement is unconditional but existential in the program.
Neither proof uses the iBLP ordinal calibration.
-/
#check BLBMS.Number.canonical
#check BLBMS.Number.codes
#check BLBMS.Number.named_finite
#check BLBMS.Number.exact_provable
#print axioms BLBMS.Number.exact_type
#print axioms BLBMS.Number.named_finite
#print axioms BLBMS.Number.exact_provable
