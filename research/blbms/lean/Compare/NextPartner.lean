import Compare.OpenBand
/-! Matching the next missing target by the all-star prefix property. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}


namespace ReadBand
variable (D : ReadBand a b h k K f x g) (A : HiddenAt a h x)
include D A

theorem unknown : ¬Chart a h x K x := by
  rintro (w|w|⟨_,w⟩)
  · exact Nat.not_le_of_lt A.face.1.1 (D.endAt w)
  · exact A.hide w
  exact Nat.lt_irrefl _ w

theorem behind (Y : Core a h y) (m : y ∈ heads a (owner a x)) (l : x<y)
    (q : parent a y=parent a x) :
    Chart a h x K (dest a x) ∧
    slotLt (g (parent a x)) (g (dest a x)) (dest b (g y)) := by
  have E := A.col.head m
  have W := Ray.direct A.graph.toForm E
  rw [q] at W
  have e := (A.graph.monotone (A.head.slot A.graph.scope) ⟨A.col,.inr m⟩
    ⟨Nat.ne_of_gt (head_mem A.atHead).1,.inr l⟩ A.star W).2 rfl
  obtain ⟨U,M⟩ := D.edge (.core Y) (Y.face A.graph.toForm) E
  have d : Chart a h x K (dest a x) := by
    rcases Nat.lt_or_ge h (dest a x) with d|d
    · exact .small (A.face.goal A.graph.toForm A.head d) (A.graph.dest_lt A.head)
    have p : parent a x≤h := Nat.le_trans (by
      rw [←A.star.finish.site_eq];exact site_le _ _) d
    have N : K (dest a y) := by
      rcases D.which U with v|v
      · exact v
      rcases W.finish.position with t|t
      · exact (Nat.not_le_of_lt (t ▸ v.1.1) p).elim
      have w := (v.col A.graph.toForm (W.finish.col.head t) A.top).1.1
      rw [owner_equal t] at w
      omega
    exact .inl (D.down N W.finish (A.star.finish.mem e.1) d e)
  rw [←M]
  exact ⟨d,D.rows.order d U A.star.finish W.finish e⟩

theorem rightPartner (Y : Core a h y) (m : y ∈ heads a (owner a x)) (l : x<y)
    (q : parent a y=parent a x) :
    Chart a h x K (dest a x) ∧
    ∃ w, w ∈ heads b (g (owner a x)) ∧ w < g y ∧
      Ray b w (g (parent a x)) (g (dest a x)) true := by
  have E := A.col.head m
  obtain ⟨d,e⟩ := D.behind A Y m l q
  have U := D.rows.slot d A.star.finish
  have Z := D.rows.head (.core Y) E
  have R := Ray.direct D.right.1.toForm Z
  have W := D.rows.slot (D.edge (.core Y) (Y.face A.graph.toForm) E).1 (A.graph.link E).target
  rw [(D.edge (.core Y) (Y.face A.graph.toForm) E).2,q] at W
  rw [R.finish.unique W.2] at R
  obtain ⟨s,t,o⟩ := D.right.2.bridge Z U.2 R e
  rw [(D.rows.atCol (.core Y) E).2,owner_equal m] at s t o
  exact ⟨d,_,s,t,o⟩
end ReadBand
end BLBMS
