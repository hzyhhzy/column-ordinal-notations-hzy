import BLBMS.Blank
/-! A sparse list of exposed vertices in a suffix. Missing vertices
are permitted only for stars with a later request in the same run. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

structure Band (a : Graph) (l : Nat) (K : Nat → Prop) : Prop where
  form : Coherent a
  lo : ∀ ⦃x⦄, K x → l ≤ x
  bound : ∀ ⦃x⦄, K x → x < a.length
  clear : ∀ ⦃x⦄, K x → ClearAt a x
  key : ∀ ⦃x⦄, l ≤ x → x<a.length → ClearAt a x → Required a x → K x

theorem ClearAt.earlier (u : ClearAt a x) (w : Within a y x) : ClearAt a y :=
  fun _ h => u _ (h.trans w)

theorem ClearAt.peer (u : ClearAt a r) (o : IsCol a r) (m : x ∈ heads a r) (s : Form a) : ClearAt a x := by
  intro z l v
  exact u _ (l.in_slot ⟨o,.inr m⟩
    (s.star_head (Nat.lt_trans l.1 l.bound) v)) v

namespace Band
variable (B : Band a l K)
include B

theorem unmarked (h : l ≤ x) (k : x<a.length) (u : ClearAt a x) (v : ¬marked a x) :
    K x := B.key h k u (.inl v)

theorem column (h : l ≤ x) (u : ClearAt a x) (e : IsCol a x) : K x :=
  B.unmarked h e.bound u (e.clear B.form.toForm)

theorem upward (h : l ≤ x) (v : Within a x y) (w : K y) : K x :=
  B.unmarked h (Nat.lt_trans v.1 v.bound) ((B.clear w).earlier v) (B.clear w x v)

theorem floor (h : l ≤ x) (v : x ≤ y) (w : K y) :
    ∃ z, K z ∧ x ≤ z ∧ z ≤ y ∧ (cell a z).depth ≤ (cell a x).depth := by
  rcases Nat.lt_or_ge (cell a y).depth (cell a x).depth with j|j
  · exact ⟨_,w,v,Nat.le_refl _,Nat.le_of_lt j⟩
  obtain ⟨z,k,m,t⟩ := level_node B.form.scope (B.bound w) j
  rcases Nat.eq_or_lt_of_le k with rfl|k
  · exact ⟨_,w,v,Nat.le_refl _,Nat.le_of_eq t⟩
  have V : Within a z y := ⟨k,m⟩
  have q : x ≤ z := Nat.le_of_not_lt fun o => by have := (V.right o v).depth; omega
  exact ⟨_,B.upward (Nat.le_trans h q) V w,q,Nat.le_of_lt k,Nat.le_of_eq t⟩

theorem hidden (h : l ≤ x) (m : x < a.length) (u : ClearAt a x) (n : ¬K x) :
    marked a x ∧ Later a x ∧ ¬BoundLeft a x := by
  have q := fun e => n (B.key h m u e)
  exact ⟨Classical.byContradiction (fun f => q (.inl f)),
    Classical.byContradiction (fun f => q (.inr (.inl f))),fun f => q (.inr (.inr f))⟩

theorem missing (h : l ≤ x) (m : x < a.length) (u : ClearAt a x) (n : ¬K x) :
    IsHead a x ∧ marked a x ∧ ¬BoundLeft a x ∧
      ∃ z, K z ∧ z ∈ heads a (owner a x) ∧ x<z ∧ parent a z=parent a x := by
  obtain ⟨q,⟨y,b,v,e⟩,w⟩ := B.hidden h m u n
  have j := B.form.toForm.star_head m q
  have O := j.ownerCol B.form.scope
  obtain ⟨z,⟨A,P⟩,t,c⟩ := last_from
    (fun z => z ∈ heads a (owner a x) ∧ parent a z=parent a x)
    (x:=y) ⟨b,e⟩ (fun _ c => (head_within c.1).bound)
  have a' := u.earlier (j.attached B.form.scope)
  refine ⟨j,q,w,z,B.key (by omega) (head_within A).bound
    (a'.peer O A B.form.toForm) (.inr (.inl ?_)),A,by omega,P⟩
  rintro ⟨y,l,t,m⟩
  rw [owner_equal A] at l
  exact Nat.not_le_of_lt t (c _ ⟨l,m.trans P⟩)

end Band
end BLBMS
