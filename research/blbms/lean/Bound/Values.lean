import Bound.Sequences
import BLBMS.Grow
/-! Successors, limits and strict growth after the actual completion pass. -/
namespace BLBMS
open Ordinal
noncomputable section
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y u n m : ℕ} {d : Bool}
variable {α β γ : Ordinal.{0}}

variable {c e : Graph}

theorem Complete.strict (s : Coherent a) (t : Coherent c) (v : a <+: c)
    (l : a.length < c.length) (q : Complete a b) (r : Complete c e) : b.length < e.length := by
  obtain ⟨d,h,_,w⟩ := (q.inserts s).attach t v
  have k := h.coherent t
  obtain ⟨f,g,_⟩ := k.total
  rw [r.unique (h.prepend g)]
  have := (g.inserts k).length_mono
  omega

theorem Standard.raw (s : Standard a) (n : ℕ) : Coherent (rawFS (normalize a) n) := by
  obtain ⟨c,u,rfl⟩ := s.original
  rw [normalize_canon]
  exact u.rawFS n

theorem Standard.grows (s : Standard a) (h : ¬ TerminalColumn a)
    (e₁ : Next a n b) (e₂ : Next a (n+1) c) : Less b c := by
  apply (e₁.nested e₂ (Nat.le_succ _)).less
  obtain ⟨⟨L,_⟩,b',x,rfl⟩ := e₁
  obtain ⟨_,c',y,rfl⟩ := e₂
  have l : 0 < (normalize a).length := by rw [length_normalize]; exact List.length_pos_iff.mpr L
  have u : (cell (normalize a) ((normalize a).length-1)).depth ≠ 0 := by
    rw [length_normalize]; exact h
  rw [length_canon,length_canon]
  exact Complete.strict (s.raw n) (s.raw (n+1)) (raw_nested _ (Nat.le_succ n))
    (raw_grows s.finished.toForm l u n) x y

namespace Term
variable (p : Term) (h : p.val ≠ []) (T : AllSeeds)

theorem fs_strict (l : ¬ TerminalColumn p.val) :
    StrictMono (fun n => valueOf T (p.fs h n)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact value_lt_iff.mpr (p.property.grows l (p.fs_spec h n) (p.fs_spec h (n+1)))

theorem value_limit (l : ¬ TerminalColumn p.val) :
    valueOf T p = ⨆ n : ℕ, valueOf T (p.fs h n) := by
  exact (p.value_fs h T).trans (Ordinal.iSup_add_one (p.fs_strict h T l))

theorem value_succ (l : TerminalColumn p.val) :
    valueOf T p = valueOf T (p.fs h 0) + 1 := by
  have q : ∀ n : ℕ, p.fs h n = p.fs h 0 := fun n => Subtype.ext
    (((p.fs_spec h n).terminal l).trans ((p.fs_spec h 0).terminal l).symm)
  rw [p.value_fs h T]
  exact le_antisymm (Ordinal.iSup_le fun n => by rw [q n])
    (Ordinal.le_iSup (fun i => valueOf T (p.fs h i) + 1) 0)

end Term

#print axioms Standard.grows
#print axioms Term.value_limit
#print axioms Term.value_succ
end
end BLBMS
