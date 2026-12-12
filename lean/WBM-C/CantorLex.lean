import CantorSum

/-! Order isomorphism with finite Cantor words over the single blocks.
    The lists in List.Lex are in ordinary reading order. -/
namespace WBMC
open WBM Relation

def Lower (b a : Tape) := TransGen Edge (.data [b]) (.data [a])

theorem Normal.split {u v} (h : Normal (u++v)) :
    Normal u ∧ Normal v ∧ ∀ x ∈ u, ∀ y ∈ v, Under x y := by
  induction u with
  | nil => exact ⟨trivial,h,by simp⟩
  | cons a u ih =>
    obtain ⟨l,r,cross⟩ := ih h.2.1
    refine ⟨⟨h.1,l,fun t e => h.2.2 t (List.mem_append_left _ e)⟩,r,?_⟩
    intro x ex y ey
    rcases List.mem_cons.mp ex with rfl|e
    · exact h.2.2 y (List.mem_append_right _ ey)
    · exact cross x e y ey

def Bounded (b : Tape) : Term → Prop
  | .top => False
  | .data w => ∀ t ∈ w, Under t b

theorem Bounded.of_first {b w} (h : Normal (w++[b])) : Bounded b (.data (w++[b])) := by
  intro t m
  rcases List.mem_append.mp m with e|e
  · exact h.split.2.2 _ e _ (by simp)
  · obtain rfl := List.mem_singleton.mp e
    exact Walk.refl

theorem Bounded.child {b x} (h : Bounded b x) (n) : Bounded b (FS x n) := by
  cases x with
  | top => contradiction
  | data u =>
    cases u with
    | nil => exact h
    | cons a u =>
      intro t m
      rcases List.mem_append.mp m with e|e
      · obtain ⟨k,t',eq,lt⟩ := pieces_group a n
        rw [eq] at e
        obtain rfl := (List.mem_replicate.mp e).2
        exact Walk.join lt (h a (by simp))
      · exact h _ (List.mem_cons_of_mem _ e)

theorem Bounded.reaches {b x y} (h : Bounded b x) (p : Walk y x) : Bounded b y := by
  induction p with
  | refl => exact h
  | step e _ ih =>
    obtain ⟨_,n,rfl⟩ := e
    exact ih (h.child n)

theorem dominates {b a v u} (h : Lower b a)
    (r : Normal (v++[b])) (s : Normal (u++[a])) :
    TransGen Edge (.data (v++[b])) (.data (u++[a])) := by
  have g : Atom a := s.mem (by simp)
  have z : ∀ p : Walk (.data (u++[a])) (.data (v++[b])), False := by
    intro p
    have k := (Bounded.of_first r).reaches p
    have ab : Under a b := k a (by simp)
    have loop := (show Walk (.data [a]) (.data [b]) from ab).before h
    exact lex_irrefl _ (path_lex loop (Standard.valid g))
  rcases ordered_below exact_top _ _ ((normal_iff _).mpr r) ((normal_iff _).mpr s) with p|p
  · rcases p.strict with eq|lt
    · exact False.elim (z (eq ▸ Walk.refl))
    · exact lt
  · exact False.elim (z p)

theorem frame_strict {v u} (p : TransGen Edge (.data v) (.data u)) (w : Stack)
    (s : Normal u) : TransGen Edge (.data (v++w)) (.data (u++w)) := by
  have e : Walk (.data (v++w)) (.data (u++w)) := (Walk.of_lt p).frame (by simp) w
  rcases e.strict with eq|lt
  · have eu : v=u := List.append_cancel_right (Term.data.inj eq)
    subst v
    exact False.elim (lex_irrefl _ (path_lex p (Standard.valid ((normal_iff _).mpr s))))
  · exact lt

theorem by_segments {v u} (p : List.Lex Lower v u)
    (h : Normal v.reverse) (k : Normal u.reverse) :
    TransGen Edge (.data v.reverse) (.data u.reverse) := by
  induction p with
  | @nil a u =>
    rw [List.reverse_cons,List.reverse_nil]
    have e : Prefix [] (u.reverse++[a]) := by
      generalize u.reverse = w
      induction w with
      | nil => exact Prefix.block a .refl
      | cons x w ih => exact ih.block x
    rcases e.walk.strict with eq|lt
    · simp at eq
    · exact lt
  | rel p =>
    rw [List.reverse_cons] at h k
    rw [List.reverse_cons,List.reverse_cons]
    exact dominates p h k
  | cons _ ih =>
    rw [List.reverse_cons] at h k
    rw [List.reverse_cons,List.reverse_cons]
    exact frame_strict (ih h.split.1 k.split.1) _ k.split.1

theorem blocks_total {v u} (h : Normal v.reverse) (k : Normal u.reverse) :
    List.Lex Lower v u ∨ v=u ∨ List.Lex Lower u v := by
  induction v generalizing u with
  | nil =>
    cases u with
    | nil => exact .inr (.inl rfl)
    | cons a u => exact .inl .nil
  | cons b v ih =>
    cases u with
    | nil => exact .inr (.inr .nil)
    | cons a u =>
      rw [List.reverse_cons] at h k
      have l : Atom b := h.mem (by simp)
      have r : Atom a := k.mem (by simp)
      rcases trichotomy ⟨_,l⟩ ⟨_,r⟩ with lt|e|lt
      · exact .inl (.rel lt)
      · have eq : Term.data [b]=.data [a] := congrArg Subtype.val e
        have eb : b=a := (List.cons.inj (Term.data.inj eq)).1
        subst b
        rcases ih h.split.1 k.split.1 with lt|eq|lt
        · exact .inl (.cons lt)
        · exact .inr (.inl (congrArg (a::·) eq))
        · exact .inr (.inr (.cons lt))
      · exact .inr (.inr (.rel lt))

theorem cantor_lex {v u} (h : Normal v.reverse) (k : Normal u.reverse) :
    TransGen Edge (.data v.reverse) (.data u.reverse) ↔ List.Lex Lower v u := by
  refine ⟨fun p => ?_,fun p => by_segments p h k⟩
  have ok := Standard.valid ((normal_iff _).mpr k)
  rcases blocks_total h k with lt|e|lt
  · exact lt
  · subst v
    exact False.elim (lex_irrefl _ (path_lex p ok))
  · have loop := TransGen.trans (by_segments lt k h) p
    exact False.elim (lex_irrefl _ (path_lex loop ok))

end WBMC
