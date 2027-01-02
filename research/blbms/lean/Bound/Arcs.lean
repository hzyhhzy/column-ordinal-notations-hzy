import Bound.Stabilize
/-! Ordinary comparison uses the domain and order of term values
over the common parameters. The extra test for a star is separate. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

def Works (Δ : Oracle D) (p a i : Obj D) := ∃ x, before x a ∧ Run Δ a p i x

def InHull (Δ : Oracle D) (p a x : Obj D) := ∃ i, before i p ∧ Run Δ a p i x

def Along (Δ : Oracle D) (p a : Obj D) (Θ : Oracle D) (q b r x y : Obj D) :=
  ∃ i, before i r ∧ Run Δ a p i x ∧ Run Θ b q i y

def Similar (Δ : Oracle D) (p a : Obj D) (Θ : Oracle D) (q b r : Obj D) :=
  (∀ i, before i r → (Works Δ p a i ↔ Works Θ q b i)) ∧
  ∀ x, before x a → ∀ y, before y b → Along Δ p a Θ q b r x y →
    (Admits x ↔ Admits y) ∧
    ∀ u, before u a → ∀ v, before v b → Along Δ p a Θ q b r u v →
      (x=u ↔ y=v) ∧ (before x u ↔ before y v)

def Arc (Δ : Oracle D) (p a q b : Obj D) := Similar Δ p a Δ q b p

def Strong (Δ : Oracle D) (p a q b : Obj D) :=
  ∀ x, before x a → ∀ y, before y b → Along Δ p a Δ q b p x y →
    (Δ a (tag D 2) x ↔ Δ b (tag D 2) y)

theorem Run.works (h : Run Δ a p i x) : Works Δ p a i := ⟨_,h.low,h⟩
theorem Run.hull (h : Run Δ a p i x) (k : before i p) : InHull Δ p a x := ⟨_,k,h⟩

theorem InHull.low (h : InHull Δ p a x) : before x a := by
  obtain ⟨_,_,l⟩ := h; exact l.low

theorem Along.low (e : Along Δ p a Θ q b r x y) : before x a ∧ before y b := by
  obtain ⟨_,_,k,h⟩ := e
  exact ⟨k.low,h.low⟩

theorem Along.symm (e : Along Δ p a Θ q b r x y) : Along Θ q b Δ p a r y x := by
  obtain ⟨i,m,k,h⟩ := e
  exact ⟨i,m,h,k⟩

theorem Along.right (e : Along Δ p a Θ q b r x y) (l : before r q) : InHull Θ q b y := by
  obtain ⟨i,m,_,h⟩ := e; exact ⟨i,Obj.trans m l,h⟩

theorem Along.left (e : Along Δ p a Θ q b p x y) : InHull Δ p a x := by
  obtain ⟨i,m,k,_⟩ := e; exact ⟨i,m,k⟩

theorem Along.weaken (e : Along Δ p a Θ q b r x y) (l : before r z) : Along Δ p a Θ q b z x y := by
  obtain ⟨i,m,k,h⟩ := e; exact ⟨i,Obj.trans m l,k,h⟩

namespace Similar
variable (s : Similar Δ p a Θ q b r)
include s

theorem limit (e : Along Δ p a Θ q b r x y) : Admits x ↔ Admits y :=
  (s.2 _ e.low.1 _ e.low.2 e).1

theorem compare (e : Along Δ p a Θ q b r x y) (t : Along Δ p a Θ q b r x' y') :
    (x=x' ↔ y=y') ∧ (before x x' ↔ before y y') :=
  (s.2 _ e.low.1 _ e.low.2 e).2 _ t.low.1 _ t.low.2 t

theorem forward (m : before i r) (h : Run Δ a p i x) : ∃ y, Run Θ b q i y := by
  obtain ⟨_,_,t⟩ := (s.1 _ m).mp h.works
  exact ⟨_,t⟩

theorem back (m : before i r) (h : Run Θ b q i y) : ∃ x, Run Δ a p i x := by
  obtain ⟨_,_,t⟩ := (s.1 _ m).mpr h.works
  exact ⟨_,t⟩

theorem symm : Similar Θ q b Δ p a r := by
  refine ⟨fun _ k => (s.1 _ k).symm,?_⟩
  intro x _ y _ e
  refine ⟨(s.limit e.symm).symm,?_⟩
  intro u _ v _ f
  exact ⟨(s.compare e.symm f.symm).1.symm,(s.compare e.symm f.symm).2.symm⟩

theorem restrict (h : before z r) : Similar Δ p a Θ q b z := by
  refine ⟨fun _ m => s.1 _ (Obj.trans m h),?_⟩
  intro x _ y _ e
  exact ⟨s.limit (e.weaken h),fun _ _ _ _ t => s.compare (e.weaken h) (t.weaken h)⟩

theorem factor (h : Along Δ p a Λ k z r x y) :
    ∃ m, Along Δ p a Θ q b r x m ∧ Along Θ q b Λ k z r m y := by
  obtain ⟨i,v,t,d⟩ := h
  obtain ⟨w,u⟩ := s.forward v t
  exact ⟨w,⟨i,v,t,u⟩,i,v,u,d⟩

theorem trans (g : Similar Θ q b Λ k z r) : Similar Δ p a Λ k z r := by
  refine ⟨fun _ v => (s.1 _ v).trans (g.1 _ v),?_⟩
  intro x _ y _ e
  obtain ⟨m,i,j⟩ := s.factor e
  refine ⟨(s.limit i).trans (g.limit j),?_⟩
  intro u _ v _ d
  obtain ⟨n,l,h⟩ := s.factor d
  have A := s.compare i l
  have B := g.compare j h
  exact ⟨A.1.trans B.1,A.2.trans B.2⟩

end Similar

theorem Arc.moves (e : Arc Δ p a q b) (h : InHull Δ p a x) :
    ∃ y, Along Δ p a Δ q b p x y := by
  obtain ⟨i,m,k⟩ := h
  obtain ⟨y,l⟩ := Similar.forward e m k
  exact ⟨y,i,m,k,l⟩

theorem Arc.trans (e : Arc Δ p a q b) (l : before p q) (g : Arc Δ q b k z) :
    Arc Δ p a k z :=
  Similar.trans e (Similar.restrict g l)

theorem Strong.trans (e : Strong Δ p a q b) (m : Arc Δ p a q b)
    (l : before p q) (g : Strong Δ q b k z) : Strong Δ p a k z := by
  intro x _ y _ r
  obtain ⟨w,i,j⟩ := Similar.factor m r
  exact (e _ i.low.1 _ i.low.2 i).trans (g _ j.low.1 _ j.low.2 (j.weaken l))

theorem Stable.run (v : Stable Δ p c b) : Run Δ c p i x → before i p → Run Δ b p i x := by
  intro e k
  exact (v.2.2.2 i k x (Obj.trans e.low (earlier v.2.2.1))).mp e

theorem Stable.hull (v : Stable Δ p c b) : InHull Δ p c x ↔ InHull Δ p b x := by
  constructor
  · rintro ⟨i,m,k⟩; exact ⟨i,m,v.run k m⟩
  rintro ⟨i,m,k⟩; exact ⟨i,m,(v.2.2.2 i m _ k.low).mpr k⟩

end GapStudy.ThreeSort.Local.Obj.BLBMS
