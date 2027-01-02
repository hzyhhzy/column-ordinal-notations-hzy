import BLBMS.FeedTrim
/-! Every label before the pivot is fixed, a column base, or a head with its partner. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

variable {s p' q' : Frame} {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}
    {c : Bool}
namespace Weld
variable (A : Weld p s q i r l t m K L F c)
include A


theorem early_push (v : p.Live e) (h : Event.lt p.a e (.start r)) : e.push F=e := by
  have w := v.older A.start A.old_on (h.resolve_right (by cases e <;> exact fun k => k.2))
  cases e <;> simp only [Event.atV] at w <;> simp only [Event.push,A.early w]

theorem classify (v : p.Live e) (h : Event.lt p.a e (.slot i)) :
    Event.lt p.a e (.start r) ∨ e=.start r ∨
    ∃ x, e=.slot x ∧ x∈heads p.a r ∧ x<l := by
  have z := (A.pivot.slot A.left.col).site_eq
  have w := A.front v h
  rcases h with k|⟨k,j⟩
  · exact .inl (.inl (z ▸ k))
  right
  cases e with
  | start x => exact .inl (congrArg _ (k.trans z))
  | slot x =>
    have s : site p.a x=r := k.trans z
    have a := v.position A.start
    rw [s] at a
    exact .inr ⟨x,rfl,a.mem (fun l => w.2.2 (congrArg _ l)),w.2.1⟩

theorem prior_head (k : x∈heads p.a r) (w : x<l) :
    F x ∈ heads s.a s.tip ∧ Ray s.a (F x) r x true := by
  obtain ⟨d,e,h⟩ := A.prior k w
  have j := Nat.lt_of_lt_of_le e A.length_lo
  rw [A.feed.apex]
  exact ⟨(A.supply.same.key.mem j).mp d,A.supply.same.ray A.finish.form h j⟩

end Weld

#print axioms Weld.classify
#print axioms Weld.prior_head
end BLBMS
