import Columns
/-! Invariant. If a native row maps to a native row, they have a common
prefix. Only the earlier positions of weakly lower grade must be fixed. -/
namespace ZWr

structure Respect (A B : Tbl) (f : Nat → Nat) : Prop where
  bound : ∀ i, i<A.length → f i < B.length
  inj : ∀ i, i<A.length → ∀ j, j<A.length → f i=f j → i=j
  src : ∀ i, i<A.length → (B.row (f i)).src=(A.row i).src
  cut : ∀ i, i<A.length → (B.row (f i)).cut=(A.row i).cut
  square : ∀ i, i<A.length → ∀ k, k<(A.row i).base.length →
      (A.row i).base.grade k ≤ A.grade i →
      (B.row (f i)).f k = f ((A.row i).f k)

variable {A B C V W : Tbl} {f g : Nat → Nat}

theorem Respect.grade (s : Respect A B f) {i} (it : i<A.length) :
    B.grade (f i) = A.grade i := by
  simp only [Tbl.grade,Wire.g,s.src i it]

theorem Respect.base (s : Respect A B f) {i} (it : i<A.length) :
    (B.row (f i)).base=(A.row i).base := by
  simp only [Wire.base,s.src i it]

theorem Respect.comp (s : Respect A B f) (t : Respect B C g) :
    Respect A C (g ∘ f) where
  bound i it := t.bound _ (s.bound _ it)
  inj i it j jt eq := s.inj i it j jt (t.inj _ (s.bound _ it) _ (s.bound _ jt) eq)
  src i it := (t.src _ (s.bound _ it)).trans (s.src i it)
  cut i it := (t.cut _ (s.bound _ it)).trans (s.cut i it)
  square i it k kt low := by
    simp only [Function.comp_apply]
    rw [t.square _ (s.bound _ it) k (by rwa [s.base it])
      (by rwa [s.base it,s.grade it]), s.square i it k kt low]

/-- Markers occur only at a birth, before any relocation to the right. -/
structure Local (D N h : Nat) (W : Tbl) (i : Nat) (e : Wire) : Prop where
  size : e.base.length ≤ i
  pos : 2≤e.g
  max : e.g≤D
  map : Respect e.base W e.f
  old : ∀ k, k<e.base.length → e.f k<i
  birth : e.base.length=i →
    e.f=id ∧ (∀ k, k<i → e.base.row k=W.row k) ∧ h≤e.g ∧ (e.g=D → i<N)
  marked : ∀ p, e.cut=some p → Native e.base p
  last : ∀ p, e.cut=some p → e.base.grade p=2 → e.g=2 ∧ e.base.length=p+1

def Shape (D N h : Nat) (W : Tbl) :=
  ∀ i, i<W.length → Local D N h W i (W.row i)

inductive Legal (D N : Nat) : Col → Prop where
  | intro {X : Col} (lim : X.h≤D) (data : Shape D N X.h X.tab)
      (prev : ∀ i, i<X.tab.length → Legal D N (X.tab.row i).src) : Legal D N X

variable {D N h i : Nat} {e : Wire} {X : Col}
theorem Legal.limit (L : Legal D N X) : X.h≤D := by cases L; assumption
theorem Legal.shape (L : Legal D N X) : Shape D N X.h X.tab := by cases L; assumption
theorem Legal.prev (L : Legal D N X) (it : i<X.tab.length) :
    Legal D N (X.tab.row i).src := by
  cases L with | intro _ _ prev => exact prev i it

theorem legal_seed (D N h : Nat) (hd : h≤D) : Legal D N (seed h) := by
  exact .intro hd (by simp [Shape,seed]) (by simp [seed])

theorem Shape.native {h i} (S : Shape D N h W) (m : Native W i) :
    (W.row i).f=id ∧ (∀ k, k<i → (W.row i).base.row k=W.row k)
      ∧ h ≤ W.grade i ∧ (W.grade i=D → i<N) :=
  (S _ m.1).birth m.2

theorem same_wire {a b : Wire} (g : a.src=b.src) (p : a.cut=b.cut)
    (u : a.f=b.f) : a=b :=
  Prod.ext g (Prod.ext p u)

structure Hit (W : Tbl) (e : Wire) (i : Nat) : Prop where
  select : e.cut=some i
  self : e.f i=i
  left : Native e.base i
  right : Native W i
  prior : ∀ k, k≤i → e.base.row k=W.row k
  fixes : ∀ y, y<i → e.base.grade y ≤ e.base.grade i → e.f y=y

theorem Hit.at_grade (H : Hit W e i) {k} (le : k≤i) :
    e.base.grade k=W.grade k := congrArg Wire.g (H.prior k le)

theorem locate {p} (L : Legal D N X) (lt : p<X.tab.length)
    (cut : (X.tab.row p).cut=some i) (eq : (X.tab.row p).f i=i) :
    Hit X.tab (X.tab.row p) i := by
  let a := X.tab.row p
  have good : Local D N X.h X.tab p a := L.shape p lt
  have S : Shape D N a.g a.base := (L.prev lt).shape
  have old := good.marked i cut
  have s := good.map
  have atSrc : (X.tab.row i).src=(a.base.row i).src := by
    simpa only [show a.f i=i from eq] using s.src i old.1
  have atCut : (X.tab.row i).cut=(a.base.row i).cut := by
    simpa only [show a.f i=i from eq] using s.cut i old.1
  have here : Native X.tab i := by
    refine ⟨by simpa only [show a.f i=i from eq] using s.bound _ old.1,?_⟩
    simpa only [Wire.base,atSrc] using old.2
  obtain ⟨f1,b1,_⟩ := S.native old
  obtain ⟨f2,b2,_⟩ := L.shape.native here
  have same : a.base.row i=X.tab.row i :=
    same_wire atSrc.symm atCut.symm (f1.trans f2.symm)
  refine ⟨cut,eq,old,here,?_,?_⟩
  · change ∀ k, k≤i → a.base.row k=X.tab.row k
    intro k le
    rcases Nat.eq_or_lt_of_le le with rfl|lk
    · exact same
    · rw [← b1 k lk,← b2 k lk,same]
  · change ∀ y, y<i → a.base.grade y ≤ a.base.grade i → a.f y=y
    intro y lt' low
    have sub : (a.base.row i).base.grade y=a.base.grade y :=
      congrArg Wire.g (b1 y lt')
    have r := s.square i old.1 y (by rwa [old.2]) (by rwa [sub])
    simpa only [show a.f i=i from eq, f1,f2,id_eq] using r.symm

end ZWr
