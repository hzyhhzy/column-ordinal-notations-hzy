import Compare.Clash
import Compare.RoomSeeds
/-! Reduction to the ordinary case for the entire standard domain. The candidate threshold is independent of the choice of a seed. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


open BTBMS.Closure


def Candidate (B E : Forest) : Prop := Legal E ∧ B≤E

theorem bounded_seed (b : IsStd B) : ∃ m, B≤BTBMS.seed m := by
  induction b with
  | seed m => exact ⟨m,le_rfl⟩
  | @expand E E' n h f ih =>
    obtain ⟨m,l⟩ := ih
    refine ⟨m,?_⟩
    by_cases v : E=Tree.empty
    · subst E
      rw [expand_empty] at f
      cases f
      exact l
    have g := std_inL h
    exact (expand_lt v g.1 g.2.1 f).le.trans l

theorem least_candidate (F : BasicFacts) (b : IsStd B) :
    ∃ a, LeastRead a (Candidate B) ∧ Less (canon a) (canon SeedRoom.shell) := by
  obtain ⟨m,h⟩ := bounded_seed b
  exact SeedRoom.least F (Candidate B) ⟨legal_std (.seed m),h⟩

theorem upward_only (F : BasicFacts) (b : IsStd B) (M : LeastRead a (Candidate B))
    (l : B<E) (g : Legal E) (p : Picks a E) : Risen a B := by
  rcases alternatives b g p l with here|extra|w
  · exact here
  · obtain ⟨u,J,S,v,t,r⟩ := extra.improves M.toHolder F
    exact (M.minimal S ⟨J,⟨t,r.le⟩,v⟩).elim
  obtain ⟨u,S,v⟩ := M.toHolder.shorter_cols F w
  exact (M.minimal S ⟨B,⟨legal_std b,le_rfl⟩,v⟩).elim

/-- The only remaining simulation obligation: a readable ordinary step in a least
    holder. Arbitrary minimality thresholds B are allowed. -/
def Simulation : Prop :=
  ∀ ⦃a : Graph⦄ ⦃B E : Forest⦄, LeastRead a (Candidate B) → B<E →
    Picks a E → InL E → stepKind E=some .ordinary →
    ∀ ⦃n J⦄, 1≤n → BTBMS.expand E n=some J → ∃ b, Smaller a b ∧ Picks b J

theorem unique_at_minimum (F : BasicFacts) (S : Simulation)
    (b : IsStd B) (M : LeastRead a (Candidate B)) (g : Candidate B E) (p : Picks a E) : B=E := by
  rcases lt_or_eq_of_le g.2 with l|e
  · obtain ⟨X,v,w,u,k⟩ := upward_only F b M l g.1 p
    have last : X.cols.getLast? ≠ some [] := fun h => by
      have j := (stepKind_deletion_iff X).mpr h
      rw [k] at j;contradiction
    obtain ⟨n,J,pos,_,r,f⟩ := cofinal_bound b w u last
    obtain ⟨c,q,z⟩ := S M u v w k pos r
    exact (M.minimal q ⟨J,⟨legal_of_inL (inL_expand w r),f.le⟩,z⟩).elim
  exact e

#print axioms least_candidate
#print axioms upward_only

end ScanRead
end BLBMS
