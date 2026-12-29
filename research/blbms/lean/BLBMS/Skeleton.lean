import BLBMS.Parallel
/-! Sufficient conditions on a map of unshadowed vertices. It can
omit nonessential stars, but it must hit all three kinds of anchor. -/
namespace BLBMS
set_option autoImplicit false

structure Skeleton (a : Graph) (h : Nat) (b : Graph) (k : Nat)
    (f : Nat → Nat) : Prop where
  source : Form a
  target : Form b
  left : IsHead a h
  right : IsHead b k
  root : f h = k
  image : ∀ ⦃x⦄, Face a h x → Face b k (f x)
  forced : ∀ ⦃x⦄, Anchor a h x → Anchor b k (f x)
  onto : ∀ ⦃y⦄, Anchor b k y → ∃ x, Anchor a h x ∧ f x = y
  strict : ∀ ⦃x y⦄, Face a h x → Face a h y → x < y → f x < f y
  depth : ∀ ⦃x⦄, Face a h x →
    (cell a x).depth+(cell b k).depth = (cell b (f x)).depth+(cell a h).depth
  kind : ∀ ⦃x⦄, Face a h x → (cell a x).column = (cell b (f x)).column
  mark : ∀ ⦃x⦄, Face a h x → (marked a x ↔ marked b (f x))
  bound : ∀ ⦃x⦄, Face a h x → IsHead a x → (dest a x ≤ h ↔ dest b (f x) ≤ k)
  edge : ∀ ⦃x⦄, Face a h x → IsHead a x → f (dest a x) = dest b (f x)

variable {a b : Graph} {h k x y : Nat} {f : Nat → Nat} {R : Rel}

theorem Skeleton.maps (p : Skeleton a h b k f) (q : Core a h x) : Core b k (f x) := by
  induction q with
  | base u => exact .base (p.forced u)
  | next u e w ih =>
    have t := u.face p.source
    have m : IsHead b (f _) := ⟨(p.image t).1.bound,(p.kind t).symm.trans e.kind⟩
    have v := p.bound t e
    rw [p.edge t e]
    exact ih.next m (by omega)

theorem Skeleton.covers (p : Skeleton a h b k f) (q : Core b k y) :
    ∃ x, Core a h x ∧ f x = y := by
  induction q with
  | base u =>
    obtain ⟨x,m,e⟩ := p.onto u
    exact ⟨x,.base m,e⟩
  | next u e w ih =>
    obtain ⟨x,m,rfl⟩ := ih
    have t := m.face p.source
    have A : IsHead a x := ⟨t.1.bound,(p.kind t).trans e.kind⟩
    have v := p.bound t A
    exact ⟨_,m.next A (by omega),p.edge t A⟩

theorem Skeleton.iso (p : Skeleton a h b k f)
    (q : ∀ ⦃x⦄, Core a h x → IsHead a x → dest a x ≤ h → R (dest a x) (f (dest a x))) :
    Iso a h b k R := by
  have s := p.source
  refine ⟨f,p.left,p.right,fun _ u => p.maps u,fun _ v => p.covers v,
    fun _ _ u v => p.strict (u.face s) (v.face s),
    fun _ u => p.depth (u.face s),fun _ u => p.kind (u.face s),fun _ u => p.mark (u.face s),
    fun _ u => p.bound (u.face s),fun _ u e _ => p.edge (u.face s) e,?_⟩
  intro x m e l
  rw [←p.edge (m.face s) e]
  exact q m e l

theorem Skeleton.simple (p : Skeleton a h b k f) : Iso a h b k (IsMap f) :=
  p.iso fun _ _ _ _ => rfl

end BLBMS
