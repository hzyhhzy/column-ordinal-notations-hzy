import Compare.BorderTable
import BLBMS.Guide
/-! Locate a missing head immediately after a partner, or at the start of its column. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

theorem Within.under (q : Within a t y) (s : inScope a) :
    ∃ z, z ∈ heads a t ∧ (y=z ∨ Within a z y) := by
  obtain ⟨z,l,w,e⟩ := level_node s q.bound q.depth
  have m : t<z := by
    rcases Nat.lt_trichotomy z t with g|rfl|g
    · have := (Within.depth (a:=a) (i:=z) (j:=t) ⟨g,Nat.lt_trans q.1 w⟩)
      omega
    · omega
    exact g
  refine ⟨z,head_spec.mpr ⟨q.right m l,e⟩,?_⟩
  rcases Nat.eq_or_lt_of_le l with rfl|k
  · exact .inl rfl
  exact .inr ⟨k,w⟩

structure HiddenAt (a : Graph) (h x : Nat) : Prop where
  graph : Coherent a
  top : IsHead a h
  face : Face a h x
  hide : ¬Core a h x

namespace HiddenAt
variable (A : HiddenAt a h x)
include A

theorem mark : marked a x := (missing A.face A.hide).1
theorem head : IsHead a x := A.graph.toForm.star_head A.face.1.bound A.mark
theorem atHead : x ∈ heads a (owner a x) := A.head.at_owner A.graph.scope
theorem col : IsCol a (owner a x) := A.head.ownerCol A.graph.scope
theorem earlier : Core a h (owner a x) :=
  (A.face.col A.graph.toForm A.head A.top).clear (A.col.clear A.graph.toForm)
theorem star : Ray a x (parent a x) (dest a x) true := by
  simpa only [show (cell a x).star=true from A.mark] using Ray.direct A.graph.toForm A.head

theorem prev (U : Face a h u) (l : u<x) (p : owner a x<u) :
    ∃ y z, NextHead a (owner a x) y x ∧ u≤y ∧ Ray a y (parent a x) z true ∧
      slotLt (parent a x) z (dest a x) := by
  obtain ⟨i,g,e⟩ := ((A.head.attached A.graph.scope).right p (Nat.le_of_lt l)).under A.graph.scope
  have d : i≤u := e.elim (fun q => Nat.le_of_eq q.symm) fun q => Nat.le_of_lt q.1
  obtain ⟨y,o,t⟩ := next_before g A.atHead (Nat.lt_of_le_of_lt d l)
  obtain ⟨z,v,w⟩ := missing_left A.graph A.face A.hide t
  refine ⟨_,_,t,?_,v,w⟩
  rcases e with rfl|q
  · exact o
  rcases Nat.eq_or_lt_of_le o with rfl|o
  · have J := (A.earlier.face A.graph.toForm).direct A.col A.graph.toForm g
    have V : site a i ≠ parent a x := by
      rw [(A.col.head g).site_eq,owner_equal g]
      exact Nat.ne_of_gt (A.head.parent_lt A.graph.scope)
    exact (U.2 i J.1 q (v.strong V).2.1).elim
  apply Nat.le_of_not_lt
  intro d
  have W := (q.right o (Nat.le_of_lt d)).depth
  have := (head_mem g).2.2
  have := (head_mem t.1).2.2
  omega

theorem after :
    ∃ y, Core a h y ∧ y ∈ heads a (owner a x) ∧ x<y ∧ parent a y=parent a x ∧
      ∀ z, Core a h z → x<z → y≤z := by
  obtain ⟨z,j,l,v,c⟩ := missing_right A.graph.toForm A.top A.face A.hide
  obtain ⟨y,⟨p,d⟩,m⟩ := first_in (fun y => Core a h y ∧ x<y) (i:=z) ⟨c,l⟩
  have u := m _ ⟨c,l⟩
  have b := (head_within j).right (Nat.lt_trans (head_mem A.atHead).1 d) u
  obtain ⟨i,r,e⟩ := b.under A.graph.scope
  have Q : y ∈ heads a (owner a x) := by
    rcases e with rfl|e
    · exact r
    have G := p.face A.graph.toForm
    have J := (A.earlier.face A.graph.toForm).direct A.col A.graph.toForm r
    rcases Nat.lt_trichotomy i x with w|rfl|w
    · have := (e.right w (Nat.le_of_lt d)).depth
      have := (head_mem A.atHead).2.2
      have := (head_mem r).2.2
      omega
    · exact (G.2 _ A.face.1 e A.mark).elim
    exact (Nat.not_le_of_lt e.1 (m i ⟨J.clear (G.2 _ J.1 e),w⟩)).elim
  exact ⟨_,p,Q,d,A.graph.parent_between A.col A.atHead Q j d u v,fun _ g t => m _ ⟨g,t⟩⟩

end HiddenAt
end BLBMS
