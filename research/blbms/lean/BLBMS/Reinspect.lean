import BLBMS.Clip

/-! Reinspecting a completed graph recovers the actual fixed references.
Normalization also clears precisely the right-spine stars. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {i n : Nat}

theorem comesBack_past (h : i < a.length) : comesBack a i ↔ past a i < a.length := by
  rw [comesBack_iff h]
  constructor
  · rintro ⟨j,g,m,d⟩
    exact Nat.lt_of_le_of_lt (past_min m g (by rwa [cell_eq_get h,cell_eq_get g])) g
  intro q
  refine ⟨_,q,past_gt h,?_⟩
  rw [← cell_eq_get q,← cell_eq_get h]
  exact past_depth q

theorem norm_cell (h : i < a.length) :
    cell (norm a) i = {cell a i with star := (cell a i).star && comesBack a i} := by
  rw [cell_eq_get (by simpa using h : i < (norm a).length),cell_eq_get h]
  simp [norm]

theorem norm_clip (a : Graph) : Clip a (norm a) := by
  refine ⟨⟨by simp,Nat.le_refl _,?_,?_⟩,?_,?_,?_⟩ <;>
    intro i l <;> have h : i < a.length := by simpa using l
  · rw [norm_cell h]
  · rw [norm_cell h]
  · rw [dest,dest,norm_cell h]
  · unfold marked; rw [norm_cell h]; exact fun u => (Bool.and_eq_true_iff.mp u).1
  intro e v
  unfold marked
  rw [norm_cell h]
  exact Bool.and_eq_true_iff.mpr ⟨v,(comesBack_past h).mpr (by simpa using e)⟩

def Exposed (a : Graph) : Prop := ∀ ⦃i⦄, i < a.length → marked a i → past a i < a.length

theorem norm_exposed (a : Graph) : Exposed (norm a) := by
  intro i l m
  have h : i < a.length := by simpa using l
  unfold marked at m
  rw [norm_cell h] at m
  have u := (comesBack_past h).mp (Bool.and_eq_true_iff.mp m).2
  have e : past a i < (norm a).length := by simpa using u
  rw [← (norm_clip a).past_eq e]
  exact e

theorem Exposed.normal (h : Exposed a) : norm a = a := by
  apply List.ext_getElem (length_norm _)
  intro i p q
  rw [← cell_eq_get p,← cell_eq_get q,norm_cell q]
  refine cell_ext rfl rfl ?_ rfl
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun l => (Bool.and_eq_true_iff.mp l).1,fun l =>
    Bool.and_eq_true_iff.mpr ⟨l,(comesBack_past q).mpr (h q l)⟩⟩

theorem Clip.canon (h : Clip a b) : BLBMS.canon b = cut b.length a := by
  have l : (a.take b.length).length = b.length := by simp [Nat.min_eq_left h.left]
  suffices p : norm b = norm (a.take b.length) from congrArg forget p
  apply List.ext_getElem (by simp [l])
  intro i u v
  have r : i < b.length := by simpa using u
  have R : i < (a.take b.length).length := by simpa using v
  have s := Nat.lt_of_lt_of_le r h.left
  rw [← cell_eq_get u,← cell_eq_get v,norm_cell r,norm_cell R,take_cell _ r]
  refine cell_ext (h.depth r).symm (h.addr r).symm ?_ (h.goal r).symm
  change ((cell b i).star && comesBack b i) = ((cell a i).star && comesBack (a.take b.length) i)
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff,Bool.and_eq_true_iff,comesBack_past r,comesBack_past R,l]
  have e : past b i < b.length ↔ past a i < b.length := by
    constructor
    · intro p; rwa [← h.symm.past_eq p]
    intro p; rwa [← h.past_eq p]
  have t : past (a.take b.length) i < b.length ↔ past a i < b.length := by
    have g := take_window a b.length
    rw [l] at g
    constructor
    · intro p; rwa [← g.symm.past_eq p]
    intro p; rwa [← g.past_eq p]
  rw [e,t]
  exact ⟨fun p => ⟨h.weak r p.1,p.2⟩,fun p => ⟨h.back r p.2 p.1,p.2⟩⟩

theorem Finished.recover (s : Finished a) (l : i < a.length) :
    readCell (a.take i) {cell a i with goal := 0} = cell a i := by
  have len : (a.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt l)]
  rcases vertex l with e|e
  · rw [readCell,if_pos (show ({cell a i with goal := 0} : Cell).column = true from e.kind),
      s.plain e]
    rfl
  have h := mismatch_none.mp (no_mismatch.mp s.done) _ l
  have g : scan (masked a i) i = (cell a i).goal :=
    Classical.not_not.mp (fun p => h ((disagree_iff e).mpr p))
  unfold masked at g
  rw [readCell, if_neg (show ¬({cell a i with goal := 0} : Cell).column = true
    from fun x => Bool.false_ne_true (e.kind.symm.trans x)),len]
  exact cell_ext rfl rfl rfl g

theorem Finished.inspect (s : Finished a) : BLBMS.inspect (forget a) = a := by
  suffices h : ∀ k, k ≤ a.length →
      BLBMS.inspect (forget (a.take k)) = a.take k by
    simpa using h _ (Nat.le_refl _)
  intro k
  induction k with
  | zero => intros; simp [forget]
  | succ k ih =>
    intro l
    have L : k < a.length := l
    have e := s.recover L
    rw [cell_eq_get L] at e
    rw [List.take_succ_eq_append_getElem L]
    have t : forget (a.take k ++ [a[k]]) =
        forget (a.take k) ++ [{a[k] with goal := 0}] := by
          rw [forget,List.map_append]; rfl
    rw [t,inspect_push,ih (by omega),push,e]

theorem Finished.normalize (s : Finished a) : BLBMS.normalize a = norm a :=
  ((norm_clip a).finished s).inspect

@[simp] theorem normalize_canon (a : Graph) : normalize (canon a) = normalize a := by
  simp [normalize]

theorem Finished.active (s : Finished a) : Finished (BLBMS.normalize a) := by
  rw [s.normalize]
  exact (norm_clip a).finished s

theorem Finished.exposed (s : Finished a) : Exposed (BLBMS.normalize a) := by
  rw [s.normalize]
  exact norm_exposed _

theorem Form.readable (s : Form a) (n : Nat) : BLBMS.readable a n := by
  unfold BLBMS.readable
  simp only [s.scope,Bool.true_and,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq]
  by_cases h : a.length = 0
  · left; left; right
    have : a = [] := List.length_eq_zero_iff.mp h
    subst a; rfl
  rcases vertex (by omega : a.length-1 < a.length) with h|h
  · exact .inl (.inl (.inr h.kind))
  by_cases k : dest a (a.length-1) = parent a (a.length-1)
  · exact .inr ((s.link h).closed k)
  exact .inl (.inr k)

end BLBMS
