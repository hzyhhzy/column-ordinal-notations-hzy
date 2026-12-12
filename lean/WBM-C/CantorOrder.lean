import CantorRule

namespace WBMC
open WBM Relation

/-- Physical prefix in the two reversed lists. The two constructors
    after refl add, respectively, one cell and one empty root. -/
inductive Prefix : Stack → Stack → Prop
  | refl {u} : Prefix u u
  | cell {v t u} (c) : Prefix v (t::u) → Prefix v ((c::t)::u)
  | root {v u} : Prefix v u → Prefix v ([]::u)

theorem Prefix.block {v u} (b) (h : Prefix v u) : Prefix v (b::u) := by
  induction b with
  | nil => exact .root h
  | cons c _ ih => exact .cell c ih

theorem Prefix.same_tail {p q} (f : Front p q) (u : Stack) :
    Prefix (p::u) (q::u) := by
  obtain ⟨s,rfl⟩ := f
  induction s with
  | nil => exact .refl
  | cons x _ ih => exact .cell x ih

theorem Prefix.copies (b u) {i j : Nat} (le : i≤j) :
    Prefix (List.replicate i b++u) (List.replicate j b++u) := by
  induction le with
  | refl => exact .refl
  | step _ ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ih.block _

theorem index_mono (b u) {i j : Nat} (le : i≤j) :
    Prefix (pieces b i ++ u) (pieces b j ++ u) := by
  cases b with
  | nil => exact .refl
  | cons c t =>
    rw [pieces,pieces]
    split
    · exact .copies _ _ (Nat.succ_le_succ le)
    · exact .same_tail (WBM.index_mono _ le) _

inductive Walk : Term → Term → Prop
  | refl {a} : Walk a a
  | step {a b c} : Edge b a → Walk c b → Walk c a

theorem Walk.join {a b c} (x : Walk c b) (y : Walk b a) : Walk c a := by
  induction y with
  | refl => exact x
  | step e _ ih => exact .step e (ih x)

theorem Walk.strict {a b} (p : Walk b a) : b=a ∨ TransGen Edge b a := by
  induction p with
  | refl => exact .inl rfl
  | step e _ ih =>
    right
    rcases ih with rfl|h
    · exact .single e
    · exact .tail h e

theorem Walk.of_lt {a b} (p : TransGen Edge b a) : Walk b a := by
  induction p with
  | single e => exact .step e .refl
  | tail _ e ih => exact .step e ih

theorem Prefix.walk {v w} (p : Prefix v w) : Walk (.data v) (.data w) := by
  induction p with
  | refl => exact .refl
  | cell c _ ih => exact .step ⟨by simp [zero],0,(cut_zero ..).symm⟩ ih
  | root _ ih => exact .step ⟨by simp [zero],0,rfl⟩ ih

theorem next_seed (n) : Edge (seed n) (seed (n+1)) := by
  match n with
  | 0 => exact ⟨by simp [seed,zero],0,rfl⟩
  | 1 => exact ⟨by simp [seed,zero],0,(open_low 0).symm⟩
  | k+2 => exact ⟨by simp [seed,zero],1,(open_high k 1).symm⟩

theorem seeds {i j} (le : i≤j) : Walk (seed i) (seed j) := by
  induction le with
  | refl => exact .refl
  | step _ ih => exact .step (next_seed _) ih

theorem choose {a} (nz : a≠zero) {i j} (le : i≤j) : Walk (FS a i) (FS a j) := by
  cases a with
  | top => exact seeds le
  | data w =>
    cases w with
    | nil => exact False.elim (nz rfl)
    | cons b u => exact (index_mono b u le).walk

theorem ordered_below {a} (h : Acc Edge a) :
    ∀ b c, Walk b a → Walk c a → Walk b c ∨ Walk c b := by
  induction h with
  | intro a _ ih =>
    intro b c x y
    cases x with
    | refl => exact .inr y
    | step e p =>
      cases y with
      | refl => exact .inl (.step e p)
      | step g q =>
        obtain ⟨nz,i,rfl⟩ := e
        obtain ⟨_,j,rfl⟩ := g
        rcases Nat.le_total i j with h|h
        · exact ih _ ⟨nz,j,rfl⟩ b c (p.join (choose nz h)) q
        · exact ih _ ⟨nz,i,rfl⟩ b c p (q.join (choose nz h))

def Standard (x : Term) := Walk x .top

theorem generated {x} : Standard x ↔ x=.top ∨ TransGen Edge x .top :=
  ⟨Walk.strict,fun h => h.elim (fun e => e.symm ▸ Walk.refl) Walk.of_lt⟩

theorem Valid.reaches {x y} (h : Valid x) (w : Walk y x) : Valid y := by
  induction w with
  | refl => exact h
  | step e _ ih =>
    obtain ⟨_,n,rfl⟩ := e
    exact ih (h.child n)

theorem Standard.valid {x} (h : Standard x) : Valid x :=
  Valid.reaches (x:=.top) trivial h

theorem Standard.child {x} (h : Standard x) (n) : Standard (FS x n) := by
  by_cases e : x=zero
  · subst x; exact h
  · exact (Walk.step ⟨e,n,rfl⟩ Walk.refl).join h

abbrev Notation := {x : Term // Standard x}

def Lt (a b : Notation) := TransGen Edge a.val b.val

theorem wellFounded : WellFounded Lt := by
  constructor
  intro a
  have h : Acc (TransGen Edge) a.val := by
    rcases generated.mp a.property with eq|e
    · rw [eq]; exact exact_top.transGen
    · exact exact_top.transGen.inv e
  exact InvImage.accAux (r:=TransGen Edge) (fun x : Notation => x.val) h a rfl

theorem trichotomy (a b : Notation) : Lt a b ∨ a=b ∨ Lt b a := by
  rcases ordered_below exact_top _ _ a.property b.property with p|p
  · rcases p.strict with e|e
    · exact .inr (.inl (Subtype.ext e))
    · exact .inl e
  · rcases p.strict with e|e
    · exact .inr (.inl (Subtype.ext e.symm))
    · exact .inr (.inr e)

theorem strict_well_order :
    WellFounded Lt ∧ (∀ a b c, Lt a b → Lt b c → Lt a c) ∧
      (∀ a b, Lt a b ∨ a=b ∨ Lt b a) :=
  ⟨wellFounded,fun _ _ _ x y => TransGen.trans x y,trichotomy⟩

end WBMC
