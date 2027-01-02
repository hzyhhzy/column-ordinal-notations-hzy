import BLBMS.SpecialStep
/-! A final unstarred root and the vertices of its reduced body
form a band. The two bodies need not coincide as physical lists. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}


def Cargo (a : Graph) (l x : Nat) := x=l ∨ Core a l x

structure Cap (a : Graph) (r l : Nat) : Prop where
  good : Healthy a
  col : IsCol a r
  top : l ∈ heads a r
  final : past a l=a.length
  path : ClearAt a l
  bare : ¬marked a l

namespace Cap
variable (H : Cap a r l)
include H

theorem head : IsHead a l := H.col.head H.top

theorem ok : Frame.Ok ⟨a,r,false⟩ :=
  ⟨H.good,H.col,last_right H.top H.final,H.path.earlier (head_within H.top)⟩

theorem opening : Opening a r l := .whole H.col H.top H.final

theorem clear (p : Core a l x) : ClearAt a x := by
  have D := p.face H.good.1.toForm
  intro z u
  rcases D.1.chain u with e|rfl|e
  · exact D.2 _ e u
  · exact H.bare
  exact H.path _ e

theorem band : Band a l (Cargo a l) := by
  have T := H.good.1.toForm
  refine ⟨H.good.1.toCoherent,?_,?_,?_,?_⟩
  · rintro x (rfl|m)
    · exact Nat.le_refl _
    exact Nat.le_of_lt (m.region T).1
  · rintro x (rfl|m)
    · exact H.head.bound
    exact m.bound T
  · rintro x (rfl|m)
    · exact H.path
    exact H.clear m
  intro x u v w g
  rcases Nat.eq_or_lt_of_le u with rfl|k
  · exact .inl rfl
  exact .inr (.base ⟨⟨⟨k,by rwa [H.final]⟩,fun _ _ n => w _ n⟩,g⟩)

end Cap

theorem Frame.AtHead.cap_of {p : Frame} (h : p.AtHead l) (w : ¬marked p.a l) :
    Cap p.a p.tip l :=
  ⟨h.ok.valid,h.ok.column,h.endData.1,h.endData.2.2,h.clear,w⟩

structure CargoMap (a b : Graph) (r l t m : Nat) (F : Nat → Nat) : Prop
    extends Bridge a b r l t m F where
  origin : Cap a r l
  result : Cap b t m
  view : r=t ∨ r ∈ visible b t
  point : F l=m
  inside : Parallel a l b m F (IsMap F)

namespace CargoMap
variable (H : CargoMap a b r l t m F)
include H

theorem low (k : Core a l x) : l<x := (k.region H.origin.good.1.toForm).1
theorem high (k : Core a l x) : m<F x := ((H.inside.image k).region H.result.good.1.toForm).1

theorem off (u : Cargo a l x) : (cell a x).depth+(cell b t).depth =
    (cell b (F x)).depth+(cell a r).depth := by
  have D := (head_mem H.origin.top).2.2
  have E := (head_mem H.result.top).2.2
  rcases u with rfl|q
  · rw [H.point]; omega
  have := H.inside.depth q; omega

theorem map : BandMap a l (Cargo a l) b m (Cargo b m) F := by
  refine ⟨H.origin.band,H.result.band,?_,?_,?_,?_,?_,?_⟩
  · rintro x (rfl|g)
    · exact .inl H.point
    exact .inr (H.inside.image g)
  · rintro y (rfl|g)
    · exact ⟨_,.inl rfl,H.point⟩
    obtain ⟨x,q,e⟩ := H.inside.onto g
    exact ⟨_,.inr q,e⟩
  · rintro x y (x1|x2) (y1|y2) q
    · omega
    · rw [x1,H.point]; exact H.high y2
    · have := H.low x2; omega
    exact H.inside.strict x2 y2 q
  · rintro x (rfl|g)
    · rw [H.point,H.origin.head.kind,H.result.head.kind]
    exact H.inside.kind g
  · rintro x (rfl|g)
    · rw [H.point]; exact iff_of_false H.origin.bare H.result.bare
    exact H.inside.mark g
  intro x y i j; have := H.off i; have := H.off j; omega
end CargoMap
end BLBMS
