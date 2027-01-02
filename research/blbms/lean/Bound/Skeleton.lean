import Bound.Traversals
/-! A skeleton isomorphism needs only a finite table, even when
the graph under test is ill-formed. -/
namespace BLBMS.Logic
open GapStudy.ThreeSort.Local.Arith
open Encodable
open scoped Classical
noncomputable section
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {P Q : X → Prop} {U : X → Y → Prop} {f g : X → Y} {Γ : Context}

set_option maxHeartbeats 1000000

set_option linter.dupNamespace false
set_option autoImplicit false



def lookup (v : List ℕ) (i : ℕ) := v[i]?.getD 0

theorem Rule.BLBMS.Logic.lookup {a : X → List ℕ} {b : X → ℕ}
    (h : Primrec a) (k : Primrec b) : Primrec (fun x => lookup (a x) (b x)) :=
  PR.indexD h k 0

def tabulate (n : ℕ) (u : ℕ → ℕ) := (List.range n).map u

theorem table_eq {n i : ℕ} {u : ℕ → ℕ} (h : i < n) :
    lookup (tabulate n u) i = u i := by
  simp [lookup,tabulate,h]

theorem has_bound (n : ℕ) (u : ℕ → ℕ) : ∃ k, ∀ i, i < n → u i < k := by
  induction n with
  | zero => exact ⟨0,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨max k (u n+1),?_⟩
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|v
    · omega
    exact Nat.lt_of_lt_of_le (h _ v) (le_max_left _ _)

theorem core_bound (a : Graph) (h : ℕ) : ∃ k, ∀ i, Core a h i → i < k := by
  obtain ⟨n,q⟩ := has_bound a.length (dest a)
  refine ⟨max n a.length,?_⟩
  intro i v
  cases v with
  | base t => exact Nat.lt_of_lt_of_le t.1.1.bound (le_max_right _ _)
  | next _ e _ => exact Nat.lt_of_lt_of_le (q _ e.bound) (le_max_left _ _)

theorem twin_iff {a : Graph} {h k : ℕ} :
    Twin a h k ↔ ∃ v, Parallel a h a k (lookup v) (Wrap a h k) := by
  refine ⟨?_,fun ⟨_,m⟩ => ⟨_,m⟩⟩
  rintro ⟨f,p⟩
  obtain ⟨n,r⟩ := core_bound a h
  let v := tabulate n f
  have s {x} (l : Core a h x) : lookup v x = f x := table_eq (r _ l)
  refine ⟨v,p.left,p.right,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x t; rw [s t]; exact p.image t
  · intro y t
    obtain ⟨x,u,e⟩ := p.onto t
    exact ⟨x,u,(s u).trans e⟩
  · intro x y t u e; rw [s t,s u]; exact p.strict t u e
  · intro x t; rw [s t]; exact p.depth t
  · intro x t; rw [s t]; exact p.kind t
  · intro x t; rw [s t]; exact p.mark t
  · intro x t e; rw [s t]; exact p.bound t e
  · intro x t e l; rw [s t,s (.next t e l)]; exact p.edge t e l
  intro x t e l; rw [s t]; exact p.outer t e l

mk_iff_of_inductive_prop BLBMS.Parallel parallel_fields
theorem Rule.BLBMS.Twin {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Twin (a x) (b x) (c x)) := by
  simp only [twin_iff,parallel_fields]
  express

theorem Rule.BLBMS.Mirrors {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Mirrors (a x) (b x)) := by
  unfold _root_.BLBMS.Mirrors
  express

mk_iff_of_inductive_prop BLBMS.Sound Sound_fields
theorem Rule.BLBMS.Sound {a : X → Graph}
    (ha : Primrec a) :
    Present (fun x => Sound (a x)) := by
  simp only [Sound_fields]
  express


mk_iff_of_inductive_prop BLBMS.Finished finished_fields
theorem Rule.BLBMS.Finished {a : X → Graph}
    (ha : Primrec a) :
    Present (fun x => Finished (a x)) := by
  simp only [finished_fields,no_mismatch]
  express

theorem Rule.BLBMS.Healthy {a : X → Graph}
    (ha : Primrec a) :
    Present (fun x => Healthy (a x)) := by
  unfold _root_.BLBMS.Healthy
  express


#print axioms Rule.BLBMS.Healthy

end
end BLBMS.Logic
