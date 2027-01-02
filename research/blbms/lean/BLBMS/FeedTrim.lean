import BLBMS.Overlap
/-! A pre-supply is exactly the physical prefix read through its end. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

variable {s p' q' : Frame} {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}
    {c : Bool}
namespace Weld
variable (A : Weld p s q i r l t m K L F c)
include A


theorem feed_edge (k : c≠true) (h : s.Last e) : q.Edge e=s.a.length := by
  cases e with
  | start => exact h.start.2.2
  | slot x =>
    have L : s.a.length=m := by rw [A.feed.length,fed,if_neg k]
    have g := (h.live A.feed.valid)
    obtain ⟨d,_,v⟩ := h.resolve_left fun j => Bool.noConfusion (j.2.symm.trans A.feed.openEnd)
    have b := (A.feed.same.key.mem g.2.2).mp d
    rw [A.feed.apex] at b
    have w := A.right.ends b (L ▸ g.2.2)
    have u := A.right.col.head b
    have z : ¬q.Enter x := fun r =>
      (A.enter_prefix g u r).elim (h.no_entry A.feed.valid) (fun j => k j.1)
    rw [Frame.edge_head u z,A.supply.same.through_eq (L.symm ▸ w)]
    exact v

theorem feed_trim (k : c≠true) (h : s.Last e) : q.trim e=s := by
  have r := A.supply.same
  have d := (h.live A.feed.valid).bound A.feed.valid
  have z : Frame.closing q.a e=Frame.closing s.a e := by
    cases e
    · rfl
    exact r.key.kind d
  rw [Frame.trim,A.feed_edge k h,r.key.base_eq d,h.base A.feed.valid,z,h.shut A.feed.valid,
    r.take,List.take_length]

end Weld

#print axioms Weld.feed_trim
end BLBMS
