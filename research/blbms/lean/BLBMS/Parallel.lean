import BLBMS.Core

/-! Isomorphisms of reduced skeletons, with an explicit external
relation. No identification of discarded subtrees is required. -/
namespace BLBMS
set_option autoImplicit false

abbrev Rel := Nat → Nat → Prop

def JoinRel (R S : Rel) (x z : Nat) := ∃ y, R x y ∧ S y z
def FlipRel (R : Rel) (x y : Nat) := R y x
def IsMap (f : Nat → Nat) (x y : Nat) := f x = y

structure Parallel (a : Graph) (h : Nat) (b : Graph) (k : Nat)
    (f : Nat → Nat) (R : Rel) : Prop where
  left : IsHead a h
  right : IsHead b k
  image : ∀ ⦃x⦄, Core a h x → Core b k (f x)
  onto : ∀ ⦃y⦄, Core b k y → ∃ x, Core a h x ∧ f x = y
  strict : ∀ ⦃x y⦄, Core a h x → Core a h y → x < y → f x < f y
  depth : ∀ ⦃x⦄, Core a h x →
    (cell a x).depth+(cell b k).depth = (cell b (f x)).depth+(cell a h).depth
  kind : ∀ ⦃x⦄, Core a h x → (cell a x).column = (cell b (f x)).column
  mark : ∀ ⦃x⦄, Core a h x → (marked a x ↔ marked b (f x))
  bound : ∀ ⦃x⦄, Core a h x → IsHead a x → (dest a x ≤ h ↔ dest b (f x) ≤ k)
  edge : ∀ ⦃x⦄, Core a h x → IsHead a x → h < dest a x → f (dest a x) = dest b (f x)
  outer : ∀ ⦃x⦄, Core a h x → IsHead a x → dest a x ≤ h → R (dest a x) (dest b (f x))

def Iso (a : Graph) (h : Nat) (b : Graph) (k : Nat) (R : Rel) :=
  ∃ f, Parallel a h b k f R

variable {a b c : Graph} {h k l x y z : Nat} {f g : Nat → Nat} {R S : Rel}

theorem Parallel.eq (p : Parallel a h b k f R) (u : Core a h x) (v : Core a h y) :
    f x = f y ↔ x = y := by
  refine ⟨fun e => ?_,congrArg f⟩
  rcases Nat.lt_trichotomy x y with m|m|m
  · exact (Nat.ne_of_lt (p.strict u v m) e).elim
  · exact m
  exact (Nat.ne_of_lt (p.strict v u m) e.symm).elim

theorem Parallel.head (p : Parallel a h b k f R) (s : Form b)
    (u : Core a h x) (m : IsHead a x) : IsHead b (f x) :=
  ⟨(p.image u).bound s,(p.kind u).symm.trans m.kind⟩

theorem Parallel.trans (p : Parallel a h b k f R) (q : Parallel b k c l g S)
    (s : Form b) : Parallel a h c l (g ∘ f) (JoinRel R S) := by
  refine ⟨p.left,q.right,fun _ m => q.image (p.image m),?_,
    fun _ _ u v w => q.strict (p.image u) (p.image v) (p.strict u v w),?_,
    fun _ m => (p.kind m).trans (q.kind (p.image m)),
    fun _ m => (p.mark m).trans (q.mark (p.image m)),?_,?_,?_⟩
  · intro z w
    obtain ⟨y,v,rfl⟩ := q.onto w
    obtain ⟨x,u,rfl⟩ := p.onto v
    exact ⟨_,u,rfl⟩
  · intro x u
    have := p.depth u
    have := q.depth (p.image u)
    simp only [Function.comp_apply]; omega
  · intro x u m
    exact (p.bound u m).trans (q.bound (p.image u) (p.head s u m))
  · intro x u m v
    have M := p.head s u m
    have B := p.bound u m
    rw [Function.comp_apply,p.edge u m v]
    exact q.edge (p.image u) M (by omega)
  intro x u m v
  exact ⟨_,p.outer u m v,q.outer (p.image u) (p.head s u m) ((p.bound u m).mp v)⟩

theorem Parallel.inverse (p : Parallel a h b k f R) (s : Form a) :
    ∃ g, Parallel b k a h g (FlipRel R) ∧ ∀ x, Core a h x → g (f x) = x := by
  classical
  let g := fun y => if q : Core b k y then (p.onto q).choose else 0
  have G (y) (m : Core b k y) : Core a h (g y) ∧ f (g y) = y := by
    dsimp only [g]; rw [dif_pos m]; exact (p.onto m).choose_spec
  have F (x) (m : Core a h x) : g (f x) = x :=
    (p.eq (G _ (p.image m)).1 m).mp (G _ (p.image m)).2
  refine ⟨g,⟨p.right,p.left,fun y m => (G y m).1,fun x m => ⟨_,p.image m,F _ m⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩,F⟩
  · intro x y u v d
    obtain ⟨i,U,rfl⟩ := p.onto u
    obtain ⟨j,V,rfl⟩ := p.onto v
    rw [F _ U,F _ V]
    rcases Nat.lt_trichotomy i j with l|l|l
    · exact l
    · subst j; omega
    have := p.strict V U l; omega
  · intro y v
    obtain ⟨i,u,rfl⟩ := p.onto v
    rw [F _ u,(p.depth u).symm]
  · intro y v
    obtain ⟨i,u,rfl⟩ := p.onto v
    rw [F _ u,p.kind u]
  · intro y v
    obtain ⟨i,u,rfl⟩ := p.onto v
    rw [F _ u,p.mark u]
  · intro y v m
    obtain ⟨i,u,rfl⟩ := p.onto v
    rw [F _ u]
    exact (p.bound u ⟨u.bound s,(p.kind u).trans m.kind⟩).symm
  · intro y v m w
    obtain ⟨i,u,rfl⟩ := p.onto v
    have U : IsHead a i := ⟨u.bound s,(p.kind u).trans m.kind⟩
    have D := p.bound u U
    have L : h < dest a i := by omega
    rw [F _ u,← p.edge u U L,F _ (u.next U L)]
  intro y v m w
  obtain ⟨i,u,rfl⟩ := p.onto v
  have U : IsHead a i := ⟨u.bound s,(p.kind u).trans m.kind⟩
  rw [F _ u]
  exact p.outer u U ((p.bound u U).mpr w)

theorem Iso.refl (u : IsHead a h) : Iso a h a h Eq := by
  exact ⟨id,u,u,fun _ m => m,fun x v => ⟨x,v,rfl⟩,fun _ _ _ _ k => k,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,
    fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem Iso.trans (p : Iso a h b k R) (q : Iso b k c l S) (s : Form b) :
    Iso a h c l (JoinRel R S) := by
  obtain ⟨_,u⟩ := p
  obtain ⟨_,v⟩ := q
  exact ⟨_,u.trans v s⟩

theorem Iso.symm (p : Iso a h b k R) (s : Form a) : Iso b k a h (FlipRel R) := by
  obtain ⟨_,u⟩ := p
  obtain ⟨_,v,_⟩ := u.inverse s
  exact ⟨_,v⟩

theorem Iso.imp (p : Iso a h b k R) (q : ∀ x y, R x y → S x y) : Iso a h b k S := by
  obtain ⟨f,u⟩ := p
  exact ⟨f,{u with outer := fun _ m e l => q _ _ (u.outer m e l)}⟩

end BLBMS
