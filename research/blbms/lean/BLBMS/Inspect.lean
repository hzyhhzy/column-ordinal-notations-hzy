import BLBMS.Domain

namespace BLBMS
set_option autoImplicit false

@[elab_as_elim] theorem by_last {α : Type} {motive : List α → Prop} (xs : List α)
    (nil : motive []) (append_singleton : ∀ ys z, motive ys → motive (ys ++ [z])) :
    motive xs := by
  have t (ys : List α) : motive ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons x vs ih => rw [List.reverse_cons]; exact append_singleton _ _ ih
  simpa using t xs.reverse

@[simp] theorem inspect_nil : inspect [] = [] := rfl

theorem inspect_push (a : Graph) (z : Cell) :
    inspect (a ++ [z]) = push (inspect a) z := by
  simp [inspect]

theorem forget_read (b : Graph) (z : Cell) :
    { readCell b z with goal := 0 } = { z with goal := 0 } := by
  unfold readCell; split <;> rfl

@[simp] theorem forget_inspect (a : Graph) : forget (inspect a) = forget a := by
  induction a using by_last with
  | nil => rfl
  | append_singleton a z ih =>
    rw [inspect_push]
    unfold forget at *
    simp only [push, List.map_append, List.map_cons, List.map_nil, forget_read,ih]

@[simp] theorem length_inspect (a : Graph) : (inspect a).length = a.length := by
  simpa only [length_forget] using congrArg List.length (forget_inspect a)

@[simp] theorem key_inspect (a : Graph) : key (inspect a) = key a := by
  simpa only [key_forget] using congrArg key (forget_inspect a)

@[simp] theorem length_normalize (a : Graph) : (normalize a).length = a.length := by
  simp [normalize]

@[simp] theorem key_normalize (a : Graph) : key (normalize a) = key a := by
  simp [normalize]

@[simp] theorem forget_idem (a : Graph) : forget (forget a) = forget a := by
  simp [forget,Function.comp_def]

@[simp] theorem forget_canon (a : Graph) : forget (canon a) = canon a := by simp [canon]

theorem forget_take (a : Graph) (n : Nat) : forget (a.take n) = (forget a).take n := by
  simp [forget]

theorem canon_forget (a : Graph) : canon (forget a) = canon a := by
  refine List.ext_getElem (by simp) ?_
  intro i l _
  have h : i < a.length := by simpa using l
  have f : i < (forget a).length := by simpa using h
  have e : comesBack (forget a) i = comesBack a i := by
    apply Bool.eq_iff_iff.mpr
    rw [comesBack_iff f,comesBack_iff h]
    simp [forget]
  unfold forget at e
  simp [canon,forget,norm,e]

theorem canon_eq_of_forget_eq {a b : Graph} (h : forget a = forget b) :
    canon a = canon b := by
  rw [←canon_forget a,←canon_forget b,h]

@[simp] theorem canon_inspect (a : Graph) : canon (inspect a) = canon a :=
  canon_eq_of_forget_eq (forget_inspect a)

@[simp] theorem canon_normalize (a : Graph) : canon (normalize a) = canon a := by
  simp [normalize]

theorem cut_inspect (a : Graph) (n : Nat) : cut n (inspect a) = cut n a := by
  apply canon_eq_of_forget_eq
  rw [forget_take,forget_take,forget_inspect]

theorem cut_normalize (a : Graph) (n : Nat) : cut n (normalize a) = cut n a := by
  rw [normalize,cut_inspect,cut_canon]

theorem readCell_correct (b : Graph) (z : Cell) : ¬disagrees (push b z) b.length := by
  have h : cell (push b z) b.length = readCell b z := by
    simp [cell,push]
  have l : (push b z).take (b.length + 1) = push b z :=
    List.take_of_length_le (by simp [push])
  have t : (push b z).take b.length = b := by simp [push]
  have r : forScan b (readCell b z) = forScan b z := by simp [forScan,forget_read]
  unfold disagrees
  simp only [l,h,t,r]
  unfold readCell
  split
  · simp [Cell.column] at *
    omega
  · simp

theorem check_push (b : Graph) (z : Cell) (h : check b = .done) :
    check (push b z) = .done := by
  apply no_mismatch.mpr
  apply mismatch_none.mpr
  intro i hi
  by_cases l : i < b.length
  · rw [push, disagrees_append l]
    exact mismatch_none.mp (no_mismatch.mp h) i l
  · have e : i = b.length := by simp [push] at hi; omega
    rw [e]
    exact readCell_correct _ _

theorem inspect_done (a : Graph) : check (inspect a) = .done := by
  induction a using by_last with
  | nil => rfl
  | append_singleton a z ih => rw [inspect_push]; exact check_push _ _ ih

theorem check_prefix {a b : Graph} (h : check b = .done) (p : a <+: b) :
    check a = .done := by
  obtain ⟨s,rfl⟩ := p
  apply no_mismatch.mpr
  apply mismatch_none.mpr
  intro i l
  rw [←disagrees_append (s:=s) l]
  exact mismatch_none.mp (no_mismatch.mp h) _ (by simp; omega)

theorem take_normalize_done (a : Graph) (n : Nat) : check ((normalize a).take n) = .done :=
  check_prefix (inspect_done _) (List.take_prefix ..)

theorem Complete.initial {a b : Graph} (n : Nat) (p : a.take n = b) (h : check a = .done) :
    Complete b b :=
  .of_done (check_prefix h (p ▸ List.take_prefix ..))

end BLBMS
