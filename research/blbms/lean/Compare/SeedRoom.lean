import Compare.Holder
import BLBMS.SpecialStep
/-! An explicit standard BLBMS term whose proper segment will hold all BTBMS seeds. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace SeedRoom

def shell : Graph := [col 0, col 0, head 1 0, col 2, head 3 1 false 2, col 2]

def run : Graph → List Nat → Option Graph
  | a, [] => some a
  | a, n::ns => if a.isEmpty || !readable (normalize a) n then none
    else (evalFS 6 a n).bind (fun b => run b ns)

theorem run_path (I : Standard a) (ns : List Nat) (r : run a ns = some b) : Standard b := by
  induction ns generalizing a with
  | nil => exact (Option.some.inj r) ▸ I
  | cons n ns ih =>
    simp only [run] at r
    split at r
    · contradiction
    rename_i f
    cases g : evalFS 6 a n with
    | none => simp [g] at r
    | some c =>
      simp only [g,Option.bind_some] at r
      refine ih (standard_step I ⟨n,Next.iff_eval.mpr ⟨?_,6,g⟩⟩) r
      simpa [Input,Bool.or_eq_true] using f

def indices : List Nat := [1,1,0,1,0,0,1,1,1,1,1,1,0,1,0,0]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem computed : run (start 3) indices=some (canon shell) := by decide +kernel

theorem standard : Standard (canon shell) := run_path (standard_seed 3) indices computed

theorem exposed : Exposed shell := by
  have t : norm shell=shell := by decide
  exact t ▸ norm_exposed shell

theorem holder : Holder shell := by
  have h := standard.tree.healthy
  have T : normalize (canon shell) = shell := by decide +kernel
  rw [T] at h
  exact ⟨h,standard.tree⟩

abbrev group := specialData shell

theorem ready : group.Ready := special_ready holder.ok.2 exposed (by decide) (by decide)

#print axioms holder
end SeedRoom

end BLBMS
