import BLBMS.Slices
/-! Moving a reading through a prefix substitution. The tip belongs to
the shared column or to the matched suffix. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


variable {p q p' q' w : Frame} {e f g : Event}


def Event.push (F : Nat → Nat) : Event → Event
  | .start x => .start (F x)
  | .slot x => .slot (F x)

theorem Event.push_at : (Event.push F e).atV=F e.atV := by cases e <;> rfl

def TailEvent (r : Nat) (K : Nat → Prop) (e : Event) :=
  e=.slot r ∨ K e.atV

structure Thread (p q : Frame) (r l t m : Nat)
    (K L : Nat → Prop) (F : Nat → Nat) (c : Bool) : Prop
    extends Stitch p.a q.a r l t m K L F c where
  start : p.Ok
  finish : q.Ok
  wide : l ≤ m
  reaches : r=t ∨ r ∈ visible q.a t
  top : p.tip=r ∨ K p.tip
  apex : q.tip=F p.tip
  lid : q.shut=p.shut
  closing : l=past p.a r → p.Closed r
  follow : c=true → p.tip=r → p.shut=false


namespace Thread
variable (A : Thread p q r l t m K L F c)
include A


theorem tip_stays : Stayed r l p.a K p.tip := by
  rcases A.top with h|h
  · rw [h]; exact A.first
  exact .inr h

theorem old_on : p.On r := by
  rcases A.top with h|h
  · exact .inr h.symm
  exact .inl (A.left.visible (A.src.lo h) (A.src.bound h))

theorem far : q.tip=t ∨ L q.tip := by
  rw [A.apex]
  rcases A.top with h|h
  · rw [h]; exact .inl A.root
  exact .inr (A.image h)

theorem new_on : q.On t := by
  rcases A.far with h|h
  · exact .inr h.symm
  exact .inl (A.right.visible (A.dst.lo h) (A.dst.bound h))

theorem visible_old : q.On r :=
  A.reaches.elim (fun h => h.symm ▸ A.new_on) A.new_on.prev

theorem on_shared : q.On (F r) := by rw [A.root]; exact A.new_on

theorem tail_stays (h : TailEvent r K e) : Stayed r l p.a K e.atV := by
  rcases h with rfl|g
  · exact A.first
  exact .inr g

theorem past_shared : p.tip < past p.a r ↔ q.tip < past q.a t := by
  rw [A.apex]
  rcases A.top with h|h
  · rw [h,A.root]
    exact iff_of_true (past_gt A.left.col.bound) (past_gt A.right.col.bound)
  exact (A.inside h).symm

theorem active_late (u : K i) : q.On (F i) ↔ p.On i := by
  unfold Frame.On
  rw [A.apex]
  rcases A.top with v|v
  · have h := Nat.lt_of_lt_of_le A.left.beginLt (A.src.lo u)
    have k := Nat.lt_of_lt_of_le A.right.beginLt (A.dst.lo (A.image u))
    rw [v,A.root]
    exact iff_of_false (by rintro (d|d); have := (visible_mem.mp d).1 <;> omega; omega)
      (by rintro (d|d); have := (visible_mem.mp d).1 <;> omega; omega)
  rw [A.vis u v,A.eq u v]

theorem active_early (h : i<r) (d : p.On i) : q.On (F i) := by
  rw [A.early h]
  apply A.visible_old.prev
  rw [←A.saved.key.vis A.left.beginLt]
  exact d.path h A.old_on.le

theorem active (u : Stayed r l p.a K i) (d : p.On i) : q.On (F i) := by
  rcases A.col_pos u (d.col A.start) with h|rfl|h
  · exact A.active_early h d
  · exact A.on_shared
  exact (A.active_late h).mpr d

theorem enter (u : K i) : q.Enter (F i) ↔ p.Enter i := by
  unfold Frame.Enter
  rw [A.apex]
  rcases A.top with v|v
  · have h := Nat.lt_of_lt_of_le A.left.beginLt (A.src.lo u)
    have k := Nat.lt_of_lt_of_le A.right.beginLt (A.dst.lo (A.image u))
    rw [v,A.root]
    exact iff_of_false (fun j => Nat.lt_asymm j.1 k) (fun j => Nat.lt_asymm j.1 h)
  exact A.within u v

theorem shut_same (u : i=r ∨ K i) : q.Closed (F i) ↔ p.Closed i := by
  have s : Stayed r l p.a K i := by rcases u with rfl|h; exact A.first; exact .inr h
  have E : F i=q.tip ↔ i=p.tip := by
    rw [A.apex]
    exact ⟨A.inject s A.tip_stays,congrArg F⟩
  unfold Frame.Closed
  rw [A.lid,E]
  refine or_congr ?_ Iff.rfl
  rcases u with rfl|h
  · rw [A.root]
    have := A.past_shared
    omega
  have U := A.enter h
  have L : F i < q.tip ↔ i < p.tip := by
    rw [A.apex]
    exact ⟨A.old_lower s A.tip_stays,A.strict_order s A.tip_stays⟩
  have D := past_gt (A.src.bound h)
  have G := past_gt (A.dst.bound (A.image h))
  unfold Frame.Enter Within at U
  omega

end Thread
end BLBMS
