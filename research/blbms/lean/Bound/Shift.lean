import Bound.Point
/-! A change of column preserving the types of all available terms.
The common parameter domain need not equal either column. -/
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

def Maps (g p a q b r x y : Obj D) := Along (Ask g) p a (Ask g) q b r x y

structure Shift (E : Engine W) (g p a q b r : Obj D) : Prop where
  left : Point E g p a
  right : Point E g q b
  common : Admits r
  start : before r p ∨ r=p
  finish : before r q ∨ r=q
  arc : Similar (Ask g) p a (Ask g) q b r

theorem shift_of_arc (P : Point E g p a) (Q : Point E g q b) (l : before p q)
    (m : Arc (Ask g) p a q b) : Shift E g p a q b p :=
  ⟨P,Q,P.base,.inr rfl,.inl l,m⟩

omit [OrderedBasis D] in
theorem before_under (e : before x r) (h : before r p ∨ r=p) : before x p :=
  h.elim (Obj.trans e) fun t => t ▸ e

namespace Shift
variable (J : Shift E g p a q b r)
include J

theorem symm : Shift E g q b p a r :=
  ⟨J.right,J.left,J.common,J.finish,J.start,J.arc.symm⟩

theorem arg : Maps g p a q b r p q :=
  ⟨_,node_below J.common _ (J.common.lt (tag_mem _ _)),J.left.arg,J.right.arg⟩

theorem fixed (m : before x r) : Maps g p a q b r x x :=
  ⟨_,node_below J.common _ m,(J.left.lit (before_under m J.start)).mpr rfl,
    (J.right.lit (before_under m J.finish)).mpr rfl⟩

theorem pairwise (s : Maps g p a q b r x y) (t : Maps g p a q b r x' y') :
    Maps g p a q b r (pair x x') (pair y y') := by
  obtain ⟨i,v,k,w⟩ := s
  obtain ⟨j,u,e,z⟩ := t
  exact ⟨_,node_below J.common 2 (J.common.pack v u),
    J.left.combine.mpr ⟨_,_,k,e,rfl⟩,J.right.combine.mpr ⟨_,_,w,z,rfl⟩⟩

theorem triple (s : Maps g p a q b r x y) (t : Maps g p a q b r x' y')
    (l : Maps g p a q b r i j) :
    Maps g p a q b r (pair x (pair x' i)) (pair y (pair y' j)) :=
  J.pairwise s (J.pairwise t l)

theorem call (s : Maps g p a q b r x y) (t : before x' a)
    (h : E.op (Ask g) a (Node n x) x') :
    ∃ y', Maps g p a q b r x' y' ∧ E.op (Ask g) b (Node n y) y' := by
  obtain ⟨i,v,l,m⟩ := s
  have X := (J.left.call_at l).mpr ⟨t,h⟩
  have L : before (atom n i) r :=
    node_below J.common _ (node_below J.common _
      (J.common.pack (node_below J.common _ (J.common.lt (tag_mem _ _))) v))
  obtain ⟨z,Z⟩ := J.arc.forward L X
  exact ⟨z,⟨_,L,X,Z⟩,((J.right.call_at m).mp Z).2⟩

theorem pure (s : Maps g p a q b r x y) (t : before x' a) (h : E.pure x x') :
    ∃ y', Maps g p a q b r x' y' ∧ E.pure y y' := by
  obtain ⟨z,m,v⟩ := J.call s t (E.op0.mpr h)
  exact ⟨_,m,E.op0.mp v⟩

theorem pure_pair (s : Maps g p a q b r x y)
    (t : before x' a) (h : E.pure x x') (k : E.pure y y') :
    Maps g p a q b r x' y' := by
  obtain ⟨z,m,v⟩ := J.pure s t h
  exact (E.single v k) ▸ m

theorem supply (s : Maps g p a q b r x y) (m : Offer E.request (Ask g) a x z) :
    ∃ w, InHull (Ask g) q b w ∧ Offer E.request (Ask g) b y w := by
  obtain ⟨v,t⟩ := pick_exists E.allowed J.left.numbers J.left.table J.left.here
    (Scope.lower J.left.here (Along.low s).1) J.left.top m
  obtain ⟨w,⟨_,k,_,u⟩,l⟩ := J.call s (t.1.low J.left.top) (E.op3.mpr t)
  exact ⟨w,⟨_,before_under k J.finish,u⟩,(E.op3.mp l).1⟩

theorem post (s : Maps g p a q b r x y) (m : Maps g p a q b r i j)
    (u : mem x a) (t : before i x) (h : Ask g x (tag D 2) i) :
    Ask g y (tag D 2) j := by
  have R := J.pairwise s m
  obtain ⟨_,_,k⟩ := J.call R (Along.low R).1 (E.op2.mpr (later_iff.mpr ⟨rfl,u,t,h⟩))
  exact (later_iff.mp (E.op2.mp k)).2.2.2

end Shift
end GapStudy.ThreeSort.Local.Obj.BLBMS
