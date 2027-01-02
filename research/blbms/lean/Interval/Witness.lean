import Interval.Chain
/-! The concrete standard term ()(1^(2,2)(3))(1,1)(3). All 48 expansions are checked by the kernel. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def stem : List Column := [[(0,.node [[(1,Tree.empty),(1,Tree.empty)],bare 2])]]

theorem stem_guard : Guard true stem := by simp [Guard,stem]

def follow : Forest → List Nat → Option Forest
  | F,[] => some F
  | F,n::ns => (BTBMS.expand F n).bind (fun Y => follow Y ns)

theorem follow_std {ns : List Nat} (u : IsStd E) (v : follow E ns=some F) : IsStd F := by
  induction ns generalizing E with
  | nil => rw [follow] at v;cases v;exact u
  | cons n ns ih =>
    rw [follow] at v
    obtain ⟨G,q,r⟩ := Option.bind_eq_some_iff.mp v
    exact ih (IsStd.expand n u q) r

def steps : List Nat := [2,1,2,0,1,1,0,1,0,0,1,0,0,0,1,1,1,0,1,0,1,1,0,1,0,0,1,0,0,0,1,0,0,2,0,0,1,0,1,1,0,0,0,0,2,1,0,0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
theorem witness_path : follow (BTBMS.seed 3) steps=some (chain stem) := by cbv

theorem witness : IsStd (chain stem) := follow_std (IsStd.seed 3) witness_path
#print axioms witness

end BLBMS.Interval
