import Bound.Total
/-! Truncation edges add no standard states or new comparisons. -/
namespace BLBMS
open Ordinal
noncomputable section
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y u n m : ℕ} {d : Bool}
variable {α β γ : Ordinal.{0}}

variable {c : Graph}

theorem Next.retains (e : Next a (n+1) b) : Prefix (parentCut a) b := by
  obtain ⟨_,x,h,rfl⟩ := e
  have E : ∀ g : Graph, g.take (g.length-1) <+: rawFS g (n+1) := by
    intro g
    unfold rawFS
    dsimp only
    split
    · exact List.prefix_rfl
    split
    · exact (specialData g).has_first (owner_le _ _) (by omega)
    exact ordinary_retains _ _
  have p := E (normalize a)
  rw [length_normalize] at p
  have u := Prefix.of_list (h.preserves (take_normalize_done _ _) p)
  change Prefix (cut _ (normalize _)) _ at u
  rw [cut_normalize] at u
  exact u

theorem Path.trans (p : Path a b) (q : Path b c) : Path a c := by
  induction q with
  | here => exact p
  | next _ m ih => exact ih.next m

theorem Standard.along (s : Standard a) (p : Path a b) : Standard b := by
  obtain ⟨n,q⟩ := s
  exact ⟨_,q.trans p⟩

theorem Standard.via_step (s : Standard a) (v : Acc Move a) (e : Prefix b a) : Path a b := by
  induction v with
  | intro a _ ih =>
    rcases Nat.eq_or_lt_of_le e.len with h|h
    · rw [e.eq h s.canonical]
      exact .here
    have ne : a ≠ [] := by
      intro l
      rw [l] at h
      exact Nat.not_lt_zero _ h
    obtain ⟨c,w,_⟩ := s.total ne 1
    have q : Step c a := ⟨_,w⟩
    have p : Path a c := .next .here q
    exact p.trans (ih c (.inl q) (s.along p) ((e.shorter h).trans w.retains))

theorem Reach.acc (p : Reach a b) (s : Acc Move a) : Acc Move b := by
  induction p with
  | here => exact s
  | more e _ ih => exact ih (s.inv e)

theorem Standard.recover_path (s : Standard a) (v : Acc Move a) (q : Reach a b) : Path a b := by
  induction q with
  | here => exact .here
  | more e _ ih =>
    have h : Path _ _ := e.elim (fun l => .next .here l) (fun l => s.via_step v l.1)
    exact h.trans (ih (s.along h) (v.inv e))

theorem InTree.standard_of (v : InTree a) (t : AllSeeds) : Standard a := by
  obtain ⟨n,q⟩ := v
  exact ⟨n,Standard.recover_path ⟨n,.here⟩ (t n) q⟩

theorem Standard.acc_of (s : Standard a) (t : AllSeeds) : Acc Move a := by
  obtain ⟨n,q⟩ := s.tree
  exact q.acc (t n)

theorem Standard.cover_of (s : Standard a) (u : Standard b) (l : Less b a) (t : AllSeeds) :
    ∃ n c, Next a n c ∧ Below b c := by
  have h := s.recover_path (s.acc_of t) (earlier_reachable localLaw s.tree u.tree l)
  suffices ∀ {x}, Path a x → x = a ∨ ∃ n c, Next a n c ∧ Below x c by
    exact (this h).resolve_left fun k => Less.irrefl _ (k ▸ l)
  intro x e
  induction e with
  | here => exact .inl rfl
  | next _ m ih =>
    right
    rcases ih with k|⟨n,c,g,f⟩
    · subst_vars
      obtain ⟨n,r⟩ := m
      exact ⟨n,_,r,.inl rfl⟩
    exact ⟨n,c,g,Below.trans (.inr (step_decreases m)) f⟩

#print axioms InTree.standard_of
#print axioms Standard.cover_of
end
end BLBMS
