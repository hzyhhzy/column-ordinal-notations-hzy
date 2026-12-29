import Bound.Static
/-! Access and assembly of the object coding the finite interface. -/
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


namespace Point
variable (P : Point E g p a) (S₀ : Equipped E)
include P

theorem hull_tag (n : ℕ) : InHull (Ask g) p a (tag D n) :=
  P.hull_lit (P.base.lt (tag_mem _ _))

theorem hull_node (n : ℕ) (h : InHull (Ask g) p a x) :
    InHull (Ask g) p a (Node n x) :=
  P.hull_pair (P.hull_tag n) h

include S₀

theorem project (h : InHull (Ask g) p a (pair x y)) :
    InHull (Ask g) p a x ∧ InHull (Ask g) p a y :=
  ⟨P.hull_call (P.hull_node 0 h) (Obj.trans (before_pair _ _).1 h.low)
    (E.op0.mpr (S₀ (step_iff.mpr (.inl ⟨rfl,rfl⟩)))),
   P.hull_call (P.hull_node 1 h) (Obj.trans (before_pair _ _).2 h.low)
    (E.op0.mpr (S₀ (step_iff.mpr (.inr (.inl ⟨rfl,rfl⟩)))))⟩

theorem lookup (h : InHull (Ask g) p a x) (l : Here i) (v : Lookup x i y) :
    InHull (Ask g) p a y :=
  P.hull_call (P.hull_node 2 (P.hull_pair h (P.hull_lit (P.base.lt l))))
    (Obj.trans (entry_low v.1) h.low)
    (E.op0.mpr (S₀ (step_iff.mpr (.inr (.inr (.inl ⟨rfl,v⟩))))))

theorem insert (h : InHull (Ask g) p a x) (k : InHull (Ask g) p a y) :
    InHull (Ask g) p a (adj x y) :=
  P.hull_call (P.hull_node 3 (P.hull_pair h k))
    (pack_adj P.top h.low k.low)
    (E.op0.mpr (S₀ (step_iff.mpr (.inr (.inr (.inr ⟨rfl,rfl⟩))))))

end Point

namespace Shift
variable (J : Shift E g p a q b r)
include J

theorem tag_map (n : ℕ) : Maps g p a q b r (tag D n) (tag D n) :=
  J.fixed (J.common.lt (tag_mem _ _))

theorem node_map (n : ℕ) (s : Maps g p a q b r x y) :
    Maps g p a q b r (Node n x) (Node n y) := J.pairwise (J.tag_map n) s

theorem insert (S₀ : Equipped E) (s : Maps g p a q b r x y)
    (t : Maps g p a q b r x' y') : Maps g p a q b r (adj x x') (adj y y') :=
  J.pure_pair (J.node_map 3 (J.pairwise s t))
    (pack_adj J.left.top (Along.low s).1 (Along.low t).1)
    (S₀ (step_iff.mpr (.inr (.inr (.inr ⟨rfl,rfl⟩)))))
    (S₀ (step_iff.mpr (.inr (.inr (.inr ⟨rfl,rfl⟩)))))

theorem put (S₀ : Equipped E) (s : Maps g p a q b r x y)
    (m : Here i) (t : Maps g p a q b r x' y') :
    Maps g p a q b r (adj x (pair i x')) (adj y (pair i y')) :=
  J.insert S₀ s (J.pairwise (J.fixed (J.common.lt m)) t)

end Shift

#print axioms Shift.put
end GapStudy.ThreeSort.Local.Obj.BLBMS
