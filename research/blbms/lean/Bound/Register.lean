import Bound.Arguments
import Bound.Recipe
/-! Simultaneous registration at all internal ordinal endpoints up
to the given bound. The result does not depend on the recipe beyond
its bounded tests on the strict initial part of the table. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

namespace Recipe

theorem next_iff : L.Next G g (pair b i) y ↔ L.Row G g b i y := by
  constructor
  · rintro ⟨_,_,_,_,e,p⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    exact p
  exact fun p => ⟨_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,p⟩

theorem Row.iff (p : L.Row G g b i y) :
    mem x y ↔ before x b ∧ L.Body G g b i x :=
  ⟨p.1 x,fun h => p.2 x h.1 h.2⟩

theorem Row.unique (p : L.Row G g b i y) (q : L.Row G g b i z) : y=z :=
  extensional fun _ => p.iff.trans q.iff.symm

theorem body_test (L : Recipe W) (d : Numerical W) (p : Refers W τ u)
    (q : Refers W τ v) (r : Refers W τ w) (l : Refers W τ u₁) (m : Refers W τ u₂) :
    Testable W τ (fun x => L.Body (u x) (v x) (w x) (u₁ x) (u₂ x)) :=
  L.check d p q r l m

theorem row_exists (L : Recipe W) (d : Numerical W)
    (s : W.has G) (u : W.has g) (t : W.has b) (v : W.has i) :
    ∃ y, W.has y ∧ L.Row G g b i y := by
  obtain ⟨A,a,m⟩ := Scope.part_set (c:=true) t
  have k := plain5 (F:=L.Body) (fun h p q l j => L.body_test d h p q l j)
    (Mark.const s) (Mark.const u) (Mark.const t) (Mark.const v) (Mark.id W)
  obtain ⟨y,l,p⟩ := k.fast.sep a
  exact ⟨y,l,fun x h => ⟨(m x).mp ((p x).mp h).1,((p x).mp h).2⟩,
    fun x j q => (p x).mpr ⟨(m x).mpr j,q⟩⟩

theorem equations (L : Recipe W) (d : Numerical W)
    (s : W.has G) (u : W.has z) (o : Ordinal z) :
    Equations W (Clock z) Earlier (L.Next G) := by
  refine ⟨Scope.product (Scope.adj u u) d.omega,Obj.earlier_test W,clock_well d u,?_,?_,?_,?_⟩
  · intro X τ g k y p q r
    exact (plain4 (F:=L.Next) (fun h p q l => L.next_test d h p q l)
      (Mark.const s) p q r).grade false 1
  · intro g h k y _ _ l _ v
    obtain ⟨b,i,e,_,rfl⟩ := (mem_product _ _ _).mp l
    rw [next_iff,next_iff]
    unfold Row Body
    rw [aligned_window o ((mem_adj _ _ _).mp e) v]
  · intro g k x y _ m _ _ p q
    obtain ⟨b,i,_,_,rfl⟩ := (mem_product _ _ _).mp m
    exact (next_iff.mp p).unique (next_iff.mp q)
  intro g k h _ l _
  obtain ⟨b,i,p,q,rfl⟩ := (mem_product _ _ _).mp l
  obtain ⟨y,m,r⟩ := L.row_exists d s h (Scope.down (Scope.adj u u) p) (Scope.down d.omega q)
  exact ⟨y,m,next_iff.mpr r⟩

theorem register (L : Recipe W) (d : Numerical W) (w : Schemas W 1)
    (s : W.has G) (u : W.has z) (o : Ordinal z) : ∃ g, W.has g ∧ L.Records G z g := by
  obtain ⟨g,p,q⟩ := (L.equations d s u o).solve (r:=0) w
  have A (b) (l : mem b z ∨ b=z) : L.Accurate G g b := by
    intro i h x m
    rw [ask_iff]
    constructor
    · rintro ⟨y,k,t⟩
      exact ((next_iff.mp (q.1.read k).2.2).iff.mp t).2
    intro f
    obtain ⟨y,_,v⟩ := q.2 _ (mem_clock.mpr ⟨l,h⟩)
    exact ⟨y,v,(next_iff.mp (q.1.read v).2.2).iff.mpr ⟨m,f⟩⟩
  exact ⟨g,p,fun _ l => A _ (.inl l),A z (.inr rfl)⟩

theorem Records.read (p : L.Records G z g) (w : mem b z ∨ b=z) : L.Accurate G g b :=
  w.elim (p.1 b) fun e => e.symm ▸ p.2

theorem Records.shrink (p : L.Records G z g) (o : Ordinal z) (m : mem b z ∨ b=z) :
    L.Records G b g := by
  rcases m with m|rfl
  · exact ⟨fun c j => p.1 c (o.1 _ m _ j),p.1 b m⟩
  exact p

#print axioms register
end Recipe
end GapStudy.ThreeSort.Local.Obj.BLBMS
