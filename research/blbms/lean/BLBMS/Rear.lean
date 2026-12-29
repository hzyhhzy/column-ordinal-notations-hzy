import BLBMS.Overlap
/-! Invert an exposed head past the supplied prefix. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

variable {s p' q' : Frame} {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}
    {c : Bool}
namespace Weld
variable (A : Weld p s q i r l t m K L F c)
include A


theorem rear (k : TailEvent t L (.slot y)) (v : q.Live (.slot y))
    (g : IsHead q.a y) (n : ¬s.Live (.slot y)) :
    ∃ x, K x ∧ F x=y ∧ p.Live (.slot x) ∧ IsHead p.a x ∧ ¬(c=true ∧ x=l) := by
  have t := k.resolve_left (fun h => g.not_col ((Event.slot.inj h).symm ▸ A.right.col))
  obtain ⟨x,m,rfl⟩ := A.onto t
  have b := A.reverse (e:=.slot x) (.inr m) v
  rcases BLBMS.vertex b.2.2 with h|h
  · exact (g.not_col (A.col m h)).elim
  refine ⟨x,m,rfl,b,h,?_⟩
  rintro ⟨c,rfl⟩
  rw [(A.post c).2.2.2.2.2.1] at n
  exact n ((A.post_bare c).1.live A.feed.valid)

theorem feed_prev (k : s.Live e) (n : q.Live f) (p : Event.lt q.a f e) : s.Live f := by
  obtain ⟨u,w⟩ := A.feed.valid.last
  have h : Event.lt q.a f u := by
    rcases w.cases A.feed.valid k with rfl|t
    · exact p
    exact p.trans ((A.supply.order k (w.live A.feed.valid)).mpr t)
  exact A.supply.earlier w n h
end Weld

#print axioms Weld.rear
#print axioms Weld.feed_prev
end BLBMS
