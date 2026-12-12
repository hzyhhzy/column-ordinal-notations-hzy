import CantorLex

/-! Forgetting that a single segment is a WBM-C term embeds the order
    of segments in the *deterministic* WBM order. A whole cut may give
    several copies, but each descends by the original index zero. -/
namespace WBMC
open WBM Relation

theorem old_step {a} (r : Ready a) (n) :
    ∀ b ∈ pieces a n, WBM.Edge (.data b) (.data a) := by
  intro b m
  cases a with
  | nil => cases m
  | cons c t =>
    rw [pieces] at m
    split at m
    · obtain rfl := (List.mem_replicate.mp m).2
      exact ⟨r.1,0,by simp [WBM.FS,WBM.cut_zero]⟩
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨r.1,n,rfl⟩

def BelowOld (a : Tape) : Term → Prop
  | .top => False
  | .data w => ∀ b ∈ w, TransGen WBM.Edge (.data b) (.data a)

theorem BelowOld.child {a x} (h : BelowOld a x) (r : Valid x) (n) :
    BelowOld a (FS x n) := by
  cases x with
  | top => contradiction
  | data u =>
    cases u with
    | nil => exact h
    | cons c u =>
      intro b m
      rcases List.mem_append.mp m with p|q
      · exact TransGen.trans (.single (old_step (r c (by simp)) n b p)) (h c (by simp))
      · exact h b (List.mem_cons_of_mem _ q)

theorem BelowOld.reaches {a x y} (h : BelowOld a x) (r : Valid x)
    (p : Walk y x) : BelowOld a y := by
  induction p with
  | refl => exact h
  | step e _ ih =>
    obtain ⟨_,n,rfl⟩ := e
    exact ih (h.child r n) (r.child n)

theorem lower_old {b a} (s : Atom a) (h : Lower b a) :
    TransGen WBM.Edge (.data b) (.data a) := by
  obtain ⟨_,⟨_,n,rfl⟩,p⟩ := first_step h
  have v : Valid (.data [a]) := Standard.valid s
  have u : BelowOld a (FS (.data [a]) n) := by
    rw [FS,List.append_nil]
    exact fun t e => .single (old_step (v a (by simp)) n t e)
  exact u.reaches (v.child _) p b (by simp)

theorem atom_embedding {b a} (t : Atom b) (s : Atom a) :
    Lower b a ↔ TransGen WBM.Edge (.data b) (.data a) := by
  refine ⟨lower_old s,fun g => ?_⟩
  have dec : ∀ {x y}, TransGen WBM.Edge x y → WBM.lex (WBM.display x) (WBM.display y) := by
    intro x y p
    induction p with
    | single e => exact WBM.edge_lex e
    | tail _ e ih => exact WBM.lex_trans ih (WBM.edge_lex e)
  rcases trichotomy ⟨_,t⟩ ⟨_,s⟩ with lt|eq|lt
  · exact lt
  · have e : Term.data [b]=.data [a] := congrArg Subtype.val eq
    have q := (List.cons.inj (Term.data.inj e)).1
    subst b
    exact False.elim (WBM.lex_irrefl _ (dec g))
  · exact False.elim (WBM.lex_irrefl _ (dec (TransGen.trans g (lower_old t lt))))

end WBMC
