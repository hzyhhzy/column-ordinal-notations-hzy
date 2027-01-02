import Bound.Strict
import Bound.Values

/-! The canonical order, also recovered from the true fundamental sequences. -/
namespace BLBMS
open Ordinal
set_option autoImplicit false
variable {a b : Graph}

theorem standard_iff : Standard a ↔ InTree a :=
  ⟨Standard.tree,fun h => h.standard_of termination⟩

theorem Standard.cut_closed (s : Standard a) (h : Prefix b a) : Standard b :=
  s.along (s.via_step (s.acc_of termination) h)

theorem Standard.path_iff (s : Standard a) (t : Standard b) :
    Path a b ↔ Below b a := by
  constructor
  · exact fun u => ((Reach.along u).decreases localLaw s.tree).imp_left Eq.symm
  rintro (rfl | l)
  · exact .here
  exact s.recover_path (s.acc_of termination) (earlier_reachable localLaw s.tree t.tree l)

noncomputable section
namespace Term

/-- The value of a standard term is the order type of its predecessors. -/
def value (p : Term) : Ordinal.{0} := valueOf termination p

theorem value_lt_limit (p : Term) : p.value < limit := value_lt termination p

theorem value_order (p q : Term) : p.value < q.value ↔ prior p q := value_lt_iff

theorem value_onto {α : Ordinal.{0}} (h : α < limit) : ∃! p : Term, p.value = α := by
  obtain ⟨p,w⟩ := exists_value (T:=termination) h
  exact ⟨p,w,fun _ u => @typein_injective _ prior wellOrder _ _ (u.trans w.symm)⟩

theorem recursive_value (p : Term) (h : p.val ≠ []) :
    p.value = ⨆ n : ℕ, (p.fs h n).value + 1 := p.value_fs h termination

theorem successor_value (p : Term) (h : p.val ≠ []) (l : TerminalColumn p.val) :
    p.value = (p.fs h 0).value + 1 := p.value_succ h termination l

theorem limit_value (p : Term) (h : p.val ≠ []) (l : ¬ TerminalColumn p.val) :
    StrictMono (fun i => (p.fs h i).value) ∧ p.value = ⨆ n : ℕ, (p.fs h n).value :=
  ⟨p.fs_strict h termination l,p.value_limit h termination l⟩

end Term

theorem limit_eq_iSup : limit = ⨆ n : ℕ, (Term.fromSeed n).value :=
  Term.limit_seed termination

/-- Same strict comparison if the limit is defined as the supremum of
the starting sequence, with no truncation edges in the term definition. -/
theorem iSup_lt_pi21 : (⨆ n : ℕ, (Term.fromSeed n).value) < Number.pi21 :=
  limit_eq_iSup.symm.trans_lt limit_lt_pi21

end
#print axioms standard_iff
#print axioms Standard.path_iff
#print axioms Term.value_onto
#print axioms Term.recursive_value
#print axioms Term.successor_value
#print axioms Term.limit_value
#print axioms iSup_lt_pi21
end BLBMS
