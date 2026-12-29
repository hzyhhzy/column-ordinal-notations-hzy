import BLBMS.Body
/-! Four rules for the reduced skeleton of one height. Internal
targets are closed under the fixed pointers, without a second scan. -/
namespace BLBMS
set_option autoImplicit false

def Later (a : Graph) (x : Nat) :=
  ∃ y, y ∈ heads a (owner a x) ∧ x < y ∧ parent a y = parent a x

def BoundLeft (a : Graph) (x : Nat) :=
  ∃ y, NextHead a (owner a x) y x ∧ Ray a y (parent a x) (dest a x) false

def Required (a : Graph) (x : Nat) := ¬marked a x ∨ ¬Later a x ∨ BoundLeft a x

def Anchor (a : Graph) (h x : Nat) := Face a h x ∧ Required a x

inductive Core (a : Graph) (h : Nat) : Nat → Prop
  | base {x} (e : Anchor a h x) : Core a h x
  | next {x} (p : Core a h x) (v : IsHead a x) (q : h < dest a x) : Core a h (dest a x)

variable {a b : Graph} {h x y t r z u v : Nat} {d : Bool}

theorem Core.face (s : Form a) (p : Core a h x) : Face a h x := by
  induction p with
  | base e => exact e.1
  | next _ e q ih => exact ih.goal s e q

theorem Core.region (s : Form a) (p : Core a h x) : Within a h x := (p.face s).1
theorem Core.bound (s : Form a) (p : Core a h x) : x < a.length := (p.region s).bound

theorem Face.clear (p : Face a h x) (m : ¬marked a x) : Core a h x := .base ⟨p,.inl m⟩

theorem IsCol.clear (s : Form a) (q : IsCol a x) : ¬marked a x :=
  fun m => q.not_head (s.star_head q.bound m)

theorem Core.column (s : Form a) (p : Core a h x) (e : IsHead a x) (q : IsHead a h) :
    Core a h (owner a x) :=
  ((p.face s).col s e q).clear (IsCol.clear s (e.ownerCol s.scope))

theorem Core.ray (s : Form a) (p : Core a h x) (q : Ray a x r y d) (l : h < y) :
    Core a h y := by
  induction q with
  | stop => exact p
  | hop e u ih => exact ih (p.next e (Nat.lt_of_lt_of_le l (u.index s))) l

theorem Core.generate (s : Form a) (p : Core a h x) :
    ∃ y d, Anchor a h y ∧ Ray a y (site a x) x d := by
  induction p with
  | base u =>
    refine ⟨_,true,u,.stop ?_⟩
    rcases vertex u.1.1.bound with e|e
    · rw [e.site_eq]; exact e.slot
    rw [e.site_eq]; exact e.slot s.scope
  | next _ e q ih =>
    obtain ⟨y,d,A,R⟩ := ih
    have r := R.thenRay (Ray.direct s e)
    rw [← (s.link e).target.site_eq] at r
    exact ⟨_,_,A,r⟩

theorem missing (p : Face a h x) (q : ¬ Core a h x) :
    marked a x ∧ Later a x ∧ ¬BoundLeft a x := by
  apply And.intro (Classical.byContradiction (fun z => q (p.clear z)))
  exact ⟨Classical.byContradiction (fun z => q (.base ⟨p,.inr (.inl z)⟩)),
    fun z => q (.base ⟨p,.inr (.inr z)⟩)⟩

theorem missing_left (s : Coherent a) (p : Face a h x) (q : ¬ Core a h x)
    (l : NextHead a (owner a x) y x) :
    ∃ z, Ray a y (parent a x) z true ∧ slotLt (parent a x) z (dest a x) := by
  have e := s.toForm.star_head p.1.bound (missing p q).1
  obtain ⟨z,b,r,g⟩ := s.next (e.ownerCol s.scope) l
  cases b
  · change z = dest a x at g
    subst z; exact ((missing p q).2.2 ⟨_,l,r⟩).elim
  exact ⟨_,r,g⟩

theorem last_from (P : Nat → Prop) (h : P x) (k : ∀ i, P i → i < t) :
    ∃ y, P y ∧ x ≤ y ∧ ∀ i, P i → i ≤ y := by
  obtain ⟨y,p,q,v,m⟩ := last_below P h (k x h)
  exact ⟨_,v,p,fun i e => Nat.le_of_not_gt fun z => Nat.not_le_of_lt (k i e) (m _ e z)⟩

theorem missing_right (s : Form a) (u : IsHead a h) (p : Face a h x) (q : ¬ Core a h x) :
    ∃ y, y ∈ heads a (owner a x) ∧ x < y ∧ parent a y = parent a x ∧ Core a h y := by
  obtain ⟨m,⟨z,j,l,k⟩,_⟩ := missing p q
  have g := s.star_head p.1.bound m
  have C := g.ownerCol s.scope
  obtain ⟨y,⟨v,w⟩,d,f⟩ := last_from
    (fun i => i ∈ heads a (owner a x) ∧ parent a i = parent a x)
    (x := z) ⟨j,k⟩ (fun _ a => (head_within a.1).bound)
  refine ⟨y,v,Nat.lt_of_lt_of_le l d,w,.base ⟨(p.col s g u).direct C s v,.inr (.inl ?_)⟩⟩
  rintro ⟨a,t,L,M⟩
  rw [owner_equal v] at t
  exact Nat.not_le_of_lt L (f _ ⟨t,M.trans w⟩)

end BLBMS
