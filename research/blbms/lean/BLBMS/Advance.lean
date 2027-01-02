import BLBMS.Bookmark
/-! Completion of a block advances either the input or the cursor. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {c : Graph}

theorem Inserts.prepend (p : Inserts a b) (q : Complete b c) : Complete a c := by
  induction p with
  | refl => exact q
  | step h _ ih => exact Complete.of_insert h.check (ih q)

theorem Need.past_prefix (p : Need a i) (h : BLBMS.check b = .done) (u : b <+: a) : b.length ≤ i := by
  obtain ⟨s,rfl⟩ := u
  apply Nat.le_of_not_gt
  intro l
  have e := p.diff
  rw [disagrees_append l] at e
  exact mismatch_none.mp (no_mismatch.mp h) _ l e

theorem Need.advance (p : Need a i) (q : Complete (fillData a i).staged c) :
    ∃ b, Inserts a b ∧ ∀ ⦃j⦄, Need b j →
      b.length - j < a.length - i ∨
      (b.length - j = a.length - i ∧ owner b j - scan b j < owner a i - scan a i) := by
  have e : (fillData a i).staged <+: (fillData a i).output := ⟨_,p.append.symm⟩
  obtain ⟨b,H,u,v,E⟩ := p.bookmark.replay (q.inserts p.stage_coherent) e
  rw [p.inflation.len,p.staged_len] at E
  refine ⟨b,.step p H,?_⟩
  intro j k
  have L := k.past_prefix q.done u
  rcases Nat.eq_or_lt_of_le L with rfl|l
  · exact .inr ⟨by omega,v.progress k⟩
  have B := k.head.bound
  exact .inl (by omega)

#print axioms Need.advance
end BLBMS
