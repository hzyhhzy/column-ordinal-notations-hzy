import Bound.Exhaust
import Bound.Presentation
import Mathlib.SetTheory.Ordinal.Family
/-! Ordinal values and cofinality for the exact fundamental sequences. -/
namespace BLBMS
open Ordinal
noncomputable section
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y u n m : ℕ} {d : Bool}
variable {α β γ : Ordinal.{0}}

namespace Term
variable {p q : Term} {T : AllSeeds}

def fromSeed (n : ℕ) : Term := ⟨start n,n,.here⟩

def fs (p : Term) (h : p.val ≠ []) (n : ℕ) : Term :=
  let e := (p.property.total h n).exists.choose_spec
  ⟨_,p.property.along (.next .here ⟨n,e⟩)⟩

theorem fs_spec (p : Term) (h : p.val ≠ []) (n : ℕ) : Next p.val n (p.fs h n).val :=
  (p.property.total h n).exists.choose_spec

def valueOf (T : AllSeeds) (p : Term) : Ordinal.{0} :=
  (@Ordinal.typein Term prior (wellOrderOf T)) p

theorem value_lt (T : AllSeeds) (p : Term) : valueOf T p < limitOf (wellOrderOf T) :=
  @typein_lt_type _ prior (wellOrderOf T) p

theorem value_lt_iff : valueOf T p < valueOf T q ↔ Less p.val q.val :=
  @typein_lt_typein _ prior (wellOrderOf T) p q

theorem exists_value (h : α < limitOf (wellOrderOf T)) : ∃ p, valueOf T p = α := by
  letI := wellOrderOf T
  exact ⟨enum prior ⟨α,h⟩,typein_enum prior h⟩

theorem value_le (l : Below p.val q.val) (T : AllSeeds) : valueOf T p ≤ valueOf T q := by
  rcases l with e|e
  · rw [show p = q from Subtype.ext e]
  exact (value_lt_iff.mpr e).le

theorem fs_mono (p : Term) (h : p.val ≠ []) (T : AllSeeds) :
    Monotone (fun n => valueOf T (p.fs h n)) := by
  intro n m l
  apply value_le
  have q := (p.fs_spec h n).nested (p.fs_spec h m) l
  exact (Nat.eq_or_lt_of_le q.len).imp
    (fun e => q.eq e (p.fs h m).property.canonical) q.less

theorem value_fs (p : Term) (h : p.val ≠ []) (T : AllSeeds) :
    valueOf T p = ⨆ n : ℕ, valueOf T (p.fs h n) + 1 := by
  refine le_antisymm (le_of_not_gt ?_) (iSup_add_one_le fun n =>
    value_lt_iff.mpr (p.fs_spec h n).decreases)
  intro l
  obtain ⟨q,Q⟩ := exists_value (l.trans (value_lt T p))
  obtain ⟨n,c,g,m⟩ := p.property.cover_of q.property (value_lt_iff.mp (Q.trans_lt l)) T
  have u : Below q.val (p.fs h n).val := by rw [←g.unique (p.fs_spec h n)]; exact m
  exact (value_le u T).not_gt ((lt_iSup_add_one (fun i => valueOf T (p.fs h i)) n).trans_eq Q.symm)

theorem value_seed_strict (T : AllSeeds) : StrictMono (fun n => valueOf T (fromSeed n)) :=
  fun _ _ h => value_lt_iff.mpr (start_lt h)

theorem limit_seed (T : AllSeeds) :
    limitOf (wellOrderOf T) = ⨆ n : ℕ, valueOf T (fromSeed n) := by
  refine le_antisymm (le_of_not_gt ?_) (Ordinal.iSup_le fun n => (value_lt T _).le)
  intro l
  obtain ⟨p,h⟩ := exists_value l
  obtain ⟨n,q⟩ := p.property.tree
  have u : Below p.val (fromSeed n).val :=
    (q.decreases localLaw ⟨n,.here _⟩).imp_left Eq.symm
  have y := (value_le u T).trans_lt (value_seed_strict T (Nat.lt_succ_self n))
  exact (h.symm.trans_lt y).not_ge (Ordinal.le_iSup (fun j => valueOf T (fromSeed j)) (n+1))

end Term

#print axioms Term.value_fs
#print axioms Term.limit_seed
end
end BLBMS
