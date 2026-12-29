import Compare.NextPartner
/-! The matched partner lies strictly between the already selected left and right parts. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}


structure FitsGap (a b : Graph) (h k x : Nat) (K : Nat → Prop) (g : Nat → Nat)
    (w : Nat) : Prop where
  old : Chart a h x K (dest a x)
  head : w ∈ heads b (g (owner a x))
  left : ∀ ⦃i⦄, Chart a h x K i → i < x → g i<w
  right : ∀ ⦃i⦄, Chart a h x K i → x < i → w<g i
  link : dest b w=g (dest a x)
  star : marked b w
  face : Face b k w

namespace ReadBand
variable (D : ReadBand a b h k K f x g) (A : HiddenAt a h x)
include D A

theorem passed (d : Chart a h x K (dest a x))
    (M : w ∈ heads b (g (owner a x))) (q : Ray b w (g (parent a x)) (g (dest a x)) true)
    (U : Chart a h x K u) (l : u<x) : g u<w := by
  rcases Nat.lt_or_ge (owner a x) u with L|L
  · have o := (A.earlier.region A.graph.toForm).1
    have R := (D.which U).resolve_left fun v => by have := D.endAt v;omega
    obtain ⟨y,z,e,p,r,t⟩ := A.prev R l L
    have Y := (A.earlier.face A.graph.toForm).direct A.col A.graph.toForm e.1
    have I : Chart a h x K y := .small Y e.2.2.1
    obtain ⟨V,G⟩ := D.ray I (A.col.head e.1) (.inr Y.1.1) r
    have B := D.rows.mem I A.col e.1
    exact Nat.lt_of_le_of_lt (D.rows.le U I p)
      ((D.right.1.prior_iff (D.rows.col (.core A.earlier) A.col) B M G q).mpr
        (D.rows.order V d r.finish A.star.finish t))
  exact Nat.lt_of_le_of_lt (D.rows.le U (.core A.earlier) L) (head_mem M).1

theorem restore : ∃ w, FitsGap a b h k x K g w := by
  obtain ⟨y,Y,m,l,r,p⟩ := A.after
  obtain ⟨d,w,M,t,q⟩ := D.rightPartner A Y m l r
  have L := fun {i} (I : Chart a h x K i) (j : i<x) => D.passed A d M q I j
  have R {i} (I : Chart a h x K i) (j : x<i) : w<g i := by
    have v : Core a h i := by
      rcases I with u|u|u
      · have := D.endAt u; have := A.face.1.1;omega
      · exact u
      have := u.2;omega
    exact Nat.lt_of_lt_of_le t (D.rows.le (.core Y) I (p _ v j))
  have o := D.basis.image A.earlier
  have C := D.rows.col (.core A.earlier) A.col
  have F := (o.face D.right.1.toForm).direct C D.right.1.toForm M
  have empty {i} (I : Core b k i) (v : w≤i) : g y≤i := by
    obtain ⟨j,J,rfl⟩ := D.basis.onto I
    rcases Nat.lt_trichotomy j x with V|rfl|V
    · exact (Nat.not_le_of_lt (L (.core J) V) v).elim
    · exact (A.hide J).elim
    exact D.rows.le (.core Y) (.core J) (p _ J V)
  have N : ¬Core b k w := fun i => Nat.not_le_of_lt t (empty i (Nat.le_refl _))
  obtain ⟨z,mz,u,zp,Z⟩ := missing_right D.right.1.toForm D.basis.right F N
  rw [owner_equal M] at mz
  have j := D.right.1.parent_between C M (D.rows.mem (.core Y) A.col m)
    mz t (empty Z (Nat.le_of_lt u)) zp
  have e := A.col.head m
  have B := D.rows.slot (D.edge (.core Y) (Y.face A.graph.toForm) e).1 (A.graph.link e).target
  rw [(D.edge (.core Y) (Y.face A.graph.toForm) e).2,r] at B
  have G := (D.right.1.link (D.rows.head (.core Y) e)).target.unique B.2
  have h := Ray.direct D.right.1.toForm (C.head M)
  rw [←j,G] at h
  exact ⟨w,d,M,fun _ => L,fun _ => R,(h.unique D.right.1.toForm q).1,
    (missing F N).1,F⟩
end ReadBand
end BLBMS
