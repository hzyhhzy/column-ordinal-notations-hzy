import BLBMS.Project
/-! Visibility after a change of reading. This includes a shorter
reading of exactly the same physical graph. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

namespace Frame

structure Subread (p q : Frame) : Prop where
  left : Ok p
  right : Ok q
  same : Same p.a q.a q.a.length
  row : p.On q.tip
  endOk : q.shut = true → p.Closed q.tip ∧ past p.a q.tip=q.a.length

theorem Live.restrict (m : p.Live e) (s : Ok p) : Subread p (p.trim e) := by
  refine ⟨s,m.project s,by rw [m.size s]; exact m.same s,m.row,?_⟩
  cases e with
  | start => intro h; contradiction
  | slot x =>
    intro h
    have l : IsCol p.a x := ⟨m.2.2,h⟩
    change p.Closed (site p.a x) ∧ past p.a (site p.a x) = _
    rw [l.site_eq,m.size s,edge_end p l]
    exact ⟨m.2.1 h,rfl⟩

namespace Subread
variable (u : Subread p q)
include u

theorem visible (l : q.On t) : p.On t := by
  rcases l with h|rfl
  · exact u.row.prev (by rwa [u.same.key.vis u.right.column.bound])
  exact u.row

theorem finish (h : q.Closed r) (l : IsCol q.a r) : p.Closed r := by
  rcases h with m|⟨rfl,k⟩
  · exact .inl (Nat.le_trans
      (u.same.key.symm.before l.bound m u.right.column.bound) u.row.le)
  exact (u.endOk k).1

theorem live (h : q.Live f) : p.Live f := by
  cases f with
  | start => exact u.visible h
  | slot x =>
    have h₀ := u.same.key.kind h.2.2
    refine ⟨?_,fun m => u.finish (h.2.1 (h₀.symm.trans m)) ⟨h.2.2,h₀.symm.trans m⟩,
      Nat.lt_of_lt_of_le h.2.2 u.same.left⟩
    rw [u.same.key.site_eq h.2.2]
    exact u.visible h.1

theorem prev (m : p.On r) (l : r ≤ q.tip) : q.On r := by
  rcases Nat.eq_or_lt_of_le l with d|t
  · exact .inr d
  left
  rw [←u.same.key.vis u.right.column.bound]
  exact m.path t u.row.le

theorem back (l : p.On r) (m : r < q.tip) (c : p.Closed r) : q.Closed r :=
  .inl (u.same.key.before (Nat.lt_trans m u.right.column.bound)
    (l.cross u.left u.row m c) u.right.column.bound)

theorem order (m : q.Live e) (n : q.Live f) : Event.lt p.a e f ↔ Event.lt q.a e f :=
  u.same.key.lt_iff (m.bound u.right) (n.bound u.right)

theorem earlier (h : q.Last e) (v : p.Live f) (l : Event.lt p.a f e) : q.Live f := by
  have t := (u.same.key.base_eq (h.live u.right |>.bound u.right)).trans (h.base u.right)
  have z : f.base p.a ≤ q.tip := Nat.le_trans l.row (Nat.le_of_eq t)
  cases f with
  | start r => exact u.prev v z
  | slot x =>
    change site p.a x ≤ q.tip at z
    have J := u.prev v.1 z
    have k : x < q.a.length ∧ ((cell p.a x).column → q.Closed x) := by
      rcases Nat.eq_or_lt_of_le z with d|d
      · rcases l with j|⟨_,y⟩
        · change site p.a x < _ at j; omega
        cases e with
        | start => contradiction
        | slot i =>
          change slotLt (site p.a x) x i at y
          have r := (v.position u.left).mem y.1
          have w : x ∈ heads p.a q.tip := d ▸ r
          have xh := (u.row.col u.left).head w
          refine ⟨?_,fun o => (xh.not_col ⟨xh.bound,o⟩).elim⟩
          rcases h with ⟨k,h⟩|⟨b,h,P⟩
          · exact Nat.lt_of_lt_of_le (head_within w).2 (Nat.le_of_eq (u.endOk h).2)
          have a := (head_mem b).1
          have u' := y.2.resolve_left (by omega)
          exact Nat.lt_trans u' (head_within b).bound
      have x' := v.older u.left u.row d
      refine ⟨Nat.lt_trans x' u.right.column.bound,fun c => ?_⟩
      have qx : site p.a x=x := IsCol.site_eq ⟨v.2.2,c⟩
      rw [qx] at d
      exact u.back (qx ▸ v.1) d (v.2.1 c)
    exact ⟨(u.same.key.site_eq k.1) ▸ J,fun g => k.2 ((u.same.key.kind k.1).trans g),k.1⟩
end Subread
end Frame
end BLBMS
