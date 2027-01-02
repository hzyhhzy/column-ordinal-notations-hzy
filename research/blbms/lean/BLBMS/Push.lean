import BLBMS.Thread
/-! Reading order and the map on marked positions. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


variable {p q p' q' w : Frame} {e f g : Event}

namespace Thread
variable (A : Thread p q r l t m K L F c)
include A


theorem closed_old (u : Stayed r l p.a K i) (d : p.On i) (h : p.Closed i) :
    q.Closed (F i) := by
  rcases A.col_pos u (d.col A.start) with v|v
  · rw [A.early v]
    exact .inl (Nat.le_trans (A.saved.key.before (Nat.lt_trans v A.left.beginLt)
      (d.cross A.start A.old_on v h) A.left.beginLt) A.visible_old.le)
  exact (A.shut_same v).mpr h

theorem row_of (u : Stayed r l p.a K e.atV) (d : p.Live e) :
    Stayed r l p.a K (e.base p.a) ∧ (e.push F).base q.a=F (e.base p.a) := by
  cases e with
  | start => exact ⟨u,rfl⟩
  | slot =>
    obtain ⟨s,k⟩ := A.keeps_slot u (d.position A.start)
    exact ⟨s,k.site_eq⟩

theorem live (u : Stayed r l p.a K e.atV) (d : p.Live e) : q.Live (e.push F) := by
  obtain ⟨y,h⟩ := A.row_of u d
  have G := A.active y d.row
  rw [←h] at G
  cases e with
  | start => exact G
  | slot i =>
    have B := (A.keeps_slot u (d.position A.start)).2.bound
    refine ⟨G,?_,B⟩
    intro k
    rcases vertex d.2.2 with v|v
    · exact A.closed_old u (v.site_eq ▸ d.1) (d.2.1 v.kind)
    exact ((A.keeps_head u v).1.not_col ⟨B,k⟩).elim

theorem new_tail (h : TailEvent r K e) : TailEvent t L (e.push F) := by
  rcases h with rfl|v
  · left; rw [Event.push,A.root]
  right; rw [Event.push_at]; exact A.image v

theorem forward (h : TailEvent r K e) (d : p.Live e) :
    TailEvent t L (e.push F) ∧ q.Live (e.push F) :=
  ⟨A.new_tail h,A.live (A.tail_stays h) d⟩

theorem rev_on (h : i=r ∨ K i) (v : q.On (F i)) : p.On i := by
  rcases h with rfl|h
  · exact A.old_on
  exact (A.active_late h).mp v

theorem row_head (u : K x) (g : IsHead p.a x) : owner p.a x=r ∨ K (owner p.a x) :=
  (A.left.owner A.left_form.scope (A.src.lo u) g).imp_right fun h =>
    A.src.upward h (g.attached A.left_form.scope) u

theorem reverse (h : TailEvent r K e) (d : q.Live (e.push F)) : p.Live e := by
  rcases h with rfl|k
  · exact A.old_on.shut A.start ((A.shut_same (.inl rfl)).mp
      (d.2.1 (A.keeps_col A.first A.left.col).kind))
  cases e with
  | start => exact (A.active_late k).mp d
  | slot i =>
    change K i at k
    change q.Live (.slot (F i)) at d
    rcases vertex (A.src.bound k) with g|g
    · have G := A.col k g
      exact ((A.active_late k).mp (G.site_eq ▸ d.1)).shut A.start
        ((A.shut_same (.inr k)).mp (d.2.1 G.kind))
    have Y := d.own (A.head k g)
    rw [(A.owner_follows k g).2] at Y
    exact (A.rev_on (A.row_head k g) Y).slot A.start (g.at_owner A.left_form.scope)

theorem old_tail (h : TailEvent t L f) (d : q.Live f) :
    ∃ e, TailEvent r K e ∧ p.Live e ∧ e.push F=f := by
  have H : ∃ e, TailEvent r K e ∧ e.push F=f := by
    rcases h with rfl|k
    · exact ⟨.slot r,.inl rfl,by rw [Event.push,A.root]⟩
    obtain ⟨x,u,m⟩ := A.onto k
    cases f with
    | start => exact ⟨.start x,.inr u,congrArg Event.start m⟩
    | slot => exact ⟨.slot x,.inr u,congrArg Event.slot m⟩
  obtain ⟨e,v,rfl⟩ := H
  exact ⟨_,v,A.reverse v d,rfl⟩

theorem strict_evt (u : Stayed r l p.a K e.atV) (v : Stayed r l p.a K f.atV)
    (d : p.Live e) (g : p.Live f) (l : Event.lt p.a e f) :
    Event.lt q.a (e.push F) (f.push F) := by
  obtain ⟨s,k⟩ := A.row_of u d
  obtain ⟨j,b⟩ := A.row_of v g
  rw [Event.lt,k,b]
  rcases l with l|⟨h,t⟩
  · exact .inl (A.strict_order s j l)
  refine .inr ⟨congrArg F h,?_⟩
  cases e <;> cases f <;> try contradiction
  · trivial
  rename_i x y
  change site q.a (F x)=F (site p.a x) at k
  change slotLt (site q.a (F x)) (F x) (F y)
  rw [k]
  exact ⟨fun E => t.1 (A.inject u s E),
    t.2.imp (congrArg F) (A.strict_order u v)⟩

theorem before_iff (u : Stayed r l p.a K e.atV) (v : Stayed r l p.a K f.atV)
    (d : p.Live e) (g : p.Live f) :
    Event.lt q.a (e.push F) (f.push F) ↔ Event.lt p.a e f := by
  refine ⟨fun h => ?_,A.strict_evt u v d g⟩
  rcases Event.trichotomy p.a e f with k|rfl|k
  · exact k
  · exact (h.ne rfl).elim
  exact (h.not_swap (A.strict_evt v u g d k)).elim

end Thread
end BLBMS
