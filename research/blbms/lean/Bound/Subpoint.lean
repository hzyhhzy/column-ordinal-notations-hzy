import Bound.Shift
/-! Cutting down to an earlier partner gives both the ordinary and
the extra post-supply comparison. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

variable {δ : X → Oracle D} {m n : ℕ} {U : Obj D → Obj D → Prop}
variable {F : Obj D → Obj D → Obj D → Prop}
variable {E : Engine W} {V : Obj D → Obj D → Prop}

theorem Maps.symm (s : Maps g p a q b r x y) : Maps g q b p a r y x := Along.symm s

namespace Shift
variable (J : Shift E g p a q b r)
include J

theorem apply_sub (s : Maps g p a q b r x y) (u : Admits x) (m : mem p x)
    (l : before i r) (k : Run (Ask g) x p i z) :
    ∃ w, Maps g p a q b r z w ∧ Run (Ask g) y q i w := by
  have R := J.triple s J.arg (J.fixed l)
  have U := Along.low s
  have T := (ord_before u.ord J.left.top.ord).mp U.1
  have X : E.op (Ask g) a (Node 1 (pair x (pair p i))) z :=
    E.op1.mpr (subrun_iff.mpr ⟨u,T,J.left.base,m,before_under l J.start,k⟩)
  obtain ⟨w,W,f⟩ := J.call R (Obj.trans k.low U.1) X
  exact ⟨w,W,(subrun_iff.mp (E.op1.mp f)).2.2.2.2.2⟩

theorem newRight (s : Maps g p a q b r x y) (u : Admits x) (m : mem p x) :
    Point E g q y := by
  have v := (J.arc.limit s).mp u
  have t := (ord_before v.ord J.right.top.ord).mp (Along.low s).2
  have l := (J.arc.compare J.arg s).2.mp (earlier m)
  exact J.right.below t v ((ord_before J.right.base.ord v.ord).mp l)

theorem retain (s : Maps g p a q b r x y) (u : Admits x) (m : mem p x)
    (f : Along (Ask g) p x (Ask g) q y r i j) :
    Maps g p a q b r i j := by
  obtain ⟨v,l,a',b'⟩ := f
  obtain ⟨w,W,k⟩ := J.apply_sub s u m l a'
  exact ((J.newRight s u m).det k b') ▸ W

theorem subshift (s : Maps g p a q b r x y) (u : Admits x) (m : mem p x) :
    Shift E g p x q y r := by
  have L := J.left.below ((ord_before u.ord J.left.top.ord).mp (Along.low s).1) u m
  have R := J.newRight s u m
  refine ⟨L,R,J.common,J.start,J.finish,?_,?_⟩
  · intro i v
    constructor
    · rintro ⟨_,_,h⟩
      obtain ⟨_,_,k⟩ := J.apply_sub s u m v h
      exact k.works
    rintro ⟨_,_,h⟩
    obtain ⟨_,_,k⟩ := J.symm.apply_sub s.symm R.top R.gap v h
    exact k.works
  intro i _ j _ t
  have Z := J.retain s u m t
  exact ⟨J.arc.limit Z,fun _ _ _ _ f => J.arc.compare Z (J.retain s u m f)⟩

theorem star (h : r=p) (s : Maps g p a q b r x y) (u : Admits x) (m : mem p x) :
    Strong (Ask g) p x q y := by
  subst r
  intro i l j k t
  have R := J.newRight s u m
  have Z := J.retain s u m t
  have X := (ord_before u.ord J.left.top.ord).mp (Along.low s).1
  have Y := (ord_before R.top.ord J.right.top.ord).mp (Along.low s).2
  exact ⟨J.post s Z X l,J.symm.post s.symm Z.symm Y k⟩

end Shift

theorem new_star (P : Point E g p a) (Q : Point E g q b)
    (m : Arc (Ask g) p a q b) (l : mem p q)
    (f : Admits x) (h : mem p x) (u : InHull (Ask g) p a x) :
    ∃ y, Maps g p a q b p x y ∧ Admits y ∧ mem q y ∧ mem y b ∧
      InHull (Ask g) q b y ∧ Arc (Ask g) p x q y ∧ Strong (Ask g) p x q y ∧
      ∀ i j, Maps g p x q y p i j → Maps g p a q b p i j := by
  have J := shift_of_arc P Q (earlier l) m
  obtain ⟨y,e⟩ := m.moves u
  have R := J.newRight e f h
  exact ⟨y,e,R.top,R.gap,(ord_before R.top.ord Q.top.ord).mp e.low.2,
    e.right (earlier l),(J.subshift e f h).arc,J.star rfl e f h,
    fun _ _ t => J.retain e f h t⟩

#print axioms new_star
end GapStudy.ThreeSort.Local.Obj.BLBMS
