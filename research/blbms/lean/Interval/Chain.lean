import Interval.Guard
/-! A pointer to a double zero column gives a family of repeated double zero columns. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def twice : Column := [zeroHead,zeroHead]

def chain (X : List Column) : Forest := cap ([]::X) twice [] []

def links (X : List Column) (n : Nat) := X++List.replicate n twice

theorem links_zero : links X 0=X := by simp [links]

theorem links_succ : links X (n+1)=links X n++[twice] := by
  rw [links,links,List.replicate_succ',List.append_assoc]

theorem link_guard (g : Guard true X) (n : Nat) : Guard true (links X n) := by
  intro _ Q l
  rcases List.mem_append.mp l with v|v
  · exact g rfl Q v
  rw [(List.mem_replicate.mp v).2];simp [twice]

theorem link_binder : start (links X (n+1))=binder true (links X n) := by
  rw [links_succ];rfl

theorem chain_loop (n : Nat) (Z : Forest) :
    (ordLoop (ordStep (capStop A [] []) (capRoot A) (cap A twice [] []) twice) n Z).cols=
      List.replicate n twice++Z.cols := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    rw [ordLoop,ih,cap_step,List.replicate_succ',List.append_assoc]
    rfl

theorem chain_out (u : IsStd (chain X)) (n : Nat) :
    BTBMS.expand (chain X) n=some (start (links X (n+1))) := by
  rw [chain,cap_out u (.inr rfl),chain_loop]
  simp [Tree.empty,Tree.cols,start,links,List.replicate_succ]

theorem chain_ne : chain X≠Tree.empty := by simp [chain,cap,Tree.empty]
#print axioms chain_out

end BLBMS.Interval
