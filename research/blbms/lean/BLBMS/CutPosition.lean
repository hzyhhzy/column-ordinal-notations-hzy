import BLBMS.FeedPosition
/-! The pivot separates the transported prefix from the suffix. Only a post shares its pivot. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

variable {s p' q' : Frame} {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}
    {c : Bool}
namespace Weld
variable (A : Weld p s q i r l t m K L F c)
include A


theorem front (v : p.Live e) (u : Event.lt p.a e (.slot i)) :
    Stayed r l p.a K e.atV ∧ e.atV<l ∧ e≠.slot r := by
  have h := (A.pivot.slot A.left.col).site_eq
  rcases u with d|⟨d,k⟩
  · have m := v.older A.start A.old_on (by rw [←h]; exact d)
    refine ⟨A.fixed m,Nat.lt_trans m A.left.beginLt,?_⟩
    rintro rfl
    exact Nat.lt_irrefl _ m
  change _=site _ _ at d
  rw [h] at d
  cases e with
  | start x =>
    change x=r at d
    subst x
    exact ⟨A.first,A.left.beginLt,by simp⟩
  | slot x =>
    change site p.a x=r at d
    change slotLt (site p.a x) _ _ at k
    rw [d] at k
    have a := v.position A.start
    rw [d] at a
    have m := a.mem k.1
    have n : x < l := by
      rcases A.pivot with ⟨_,h⟩|⟨j,y⟩
      · rw [h]; exact (head_mem m).2.1
      rw [←j]
      exact a.before ⟨A.left.col,.inr y⟩ k (A.left.col.head y)
    exact ⟨.inl ⟨.inr (.inr (.inl ⟨m,n⟩)),n⟩,n,fun t => k.1 (Event.slot.inj t)⟩

theorem tail_order (h : TailEvent r K e) (v : p.Live e) :
    e=.slot i ∨ Event.lt p.a (.slot i) e := by
  rcases Event.trichotomy p.a e (.slot i) with k|k|k
  · have M := A.front v k
    exact (h.elim M.2.2 (fun a => Nat.not_le_of_lt M.2.1 (A.src.lo a))).elim
  exact .inl k
  exact .inr k

theorem push_eq (s : Stayed r l p.a K e.atV) (w : Stayed r l p.a K f.atV)
    (h : e.push F=f.push F) : e=f := by
  cases e <;> cases f <;> simp only [Event.push,Event.start.injEq,Event.slot.injEq] at h ⊢
  · exact A.inject s w h
  · contradiction
  · contradiction
  exact A.inject s w h

theorem from_front (v : p.Live e) (k : Stayed r l p.a K e.atV) (w : ¬TailEvent r K e) :
    s.Live (e.push F) := by
  have h := k.resolve_right (fun t => w (.inr t))
  apply A.reads (A.live k v)
  · rw [Event.push_at]; exact A.old_small k h.2
  intro m
  have a : e.push F=Event.push F (.slot r) := by rw [m,Event.push,A.root]
  exact w (.inl (A.push_eq k A.first a))

theorem pushed_front (v : p.Live e) (u : Event.lt p.a e (.slot i)) :
    s.Live (e.push F) := by
  have k := A.front v u
  exact A.from_front v k.1
    (fun w => w.elim k.2.2 (fun h => Nat.not_le_of_lt k.2.1 (A.src.lo h)))

theorem post_pivot (h : c=true) : F i=m := by
  rw [A.post_cut h]
  exact (A.post h).2.2.2.2.2.1

end Weld

#print axioms Weld.pushed_front
#print axioms Weld.tail_order
end BLBMS
