import BLBMS.Frame
/-! Targets and partners of a visible head are visible.
Only unstarred heads can be entrances. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l u v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Within.child {x : Nat} (l : Within a r x) (s : inScope a) :
    ∃ i, i ∈ heads a r ∧ (i=x ∨ Within a i x) := by
  have d := l.depth
  by_cases e : (cell a x).depth = (cell a r).depth + 1
  · exact ⟨x,head_spec.mpr ⟨l,e⟩,.inl rfl⟩
  have w := owner_within s l.bound (by omega)
  have v := (scope_at s l.bound).1.resolve_left (by omega)
  have g : Within a r (owner a x) := by
    rcases l.chain w with m|m|m
    · exact m
    · rw [←m] at v; omega
    have := m.depth; omega
  obtain ⟨i,h,t⟩ := g.child s
  exact ⟨i,h,.inr (t.elim (fun k => k.symm ▸ w) (fun k => k.trans w))⟩
termination_by x
decreasing_by exact w.1

namespace Frame

theorem Live.row (m : p.Live e) : p.On (e.base p.a) := by
  cases e
  · exact m
  exact m.1

theorem Live.bound (m : p.Live e) (s : Ok p) : e.atV < p.a.length := by
  cases e
  · exact (m.row.col s).bound
  exact m.2.2

theorem Live.position (m : p.Live (.slot x)) (s : Ok p) : Slot p.a (site p.a x) x := by
  rcases vertex m.2.2 with l|l
  · rw [l.site_eq]; exact l.slot
  rw [l.site_eq]; exact l.slot s.form.scope

theorem Live.own (m : p.Live (.slot x)) (h : IsHead p.a x) :
    p.On (owner p.a x) := h.site_eq ▸ m.1

theorem Live.clear (m : p.Live e) (s : Ok p) : ClearAt p.a e.atV := by
  cases e with
  | start r => exact m.row.clear s
  | slot x =>
    intro z g k
    have t := s.form.star_head (Nat.lt_trans g.1 g.bound) k
    exact m.1.clear s _ (g.in_slot (m.position s) t) k

theorem On.slot (m : p.On r) (s : Ok p) (e : x ∈ heads p.a r) : p.Live (.slot x) := by
  have h := (m.col s).head e
  have k : Slot p.a r x := ⟨m.col s,.inr e⟩
  exact ⟨k.site_eq.symm ▸ m,fun q => (h.not_col ⟨h.bound,q⟩).elim,h.bound⟩

theorem On.shut (m : p.On r) (s : Ok p) (l : p.Closed r) : p.Live (.slot r) :=
  ⟨(m.col s).site_eq.symm ▸ m,fun _ => l,(m.col s).bound⟩

theorem Live.goal (m : p.Live (.slot x)) (s : Ok p) (h : IsHead p.a x) :
    p.Live (.slot (dest p.a x)) := by
  have u := m.own h
  have r := u.prev (root_address s.form.scope h.bound h.kind).1
  have k := s.form.link h
  rcases k.target.position with v|v
  · rw [v]; exact r.shut s (.inl (Nat.le_trans (k.closed v) u.le))
  exact r.slot s v

theorem Live.goal_lt (_m : p.Live (.slot x)) (s : Ok p) (h : IsHead p.a x) :
    Event.lt p.a (.slot (dest p.a x)) (.start (owner p.a x)) :=
  .inl (show site p.a (dest p.a x) < owner p.a x from
    Nat.lt_of_le_of_lt (site_le _ _) (s.form.link h).pastTarget)

theorem Live.ray (m : p.Live (.slot x)) (s : Ok p) {b : Bool} (t : Ray p.a x r y b) :
    p.Live (.slot y) := by
  induction t with
  | stop => exact m
  | hop e _ ih => exact ih (m.goal s e)

theorem On.cross (_m : p.On r) (s : Ok p) (k : p.On t) (g : r<t) (v : p.Closed r) :
    past p.a r ≤ t := by

  have u : past p.a r ≤ p.tip := v.resolve_right (fun e => by have := k.le; omega)
  apply Nat.le_of_not_lt
  intro l
  have b : Within p.a r t := ⟨g,l⟩
  rcases k with o|rfl
  · exact Nat.not_lt_of_ge u (b.older o s.column.bound).2
  exact Nat.not_lt_of_ge u l

theorem On.inside (_m : p.On r) (s : Ok p) (k : p.On t)
    (e : Within p.a r t) : p.tip < past p.a r := by
  rcases k with o|rfl
  · exact (e.older o s.column.bound).2
  exact e.2

theorem Enter.visible (u : p.Enter x) (s : Ok p) (h : IsHead p.a x) :
    p.Live (.slot x) := by
  have j := (h.attached s.form.scope).trans u
  have q : p.On (owner p.a x) := .inl (visible_mem.mpr
    ⟨j.1,(h.ownerCol s.form.scope).kind,fun _ l v => Nat.le_of_lt (j.right l v).depth⟩)
  exact q.slot s (h.at_owner s.form.scope)

theorem Enter.final (u : p.Enter x) (s : Ok p) : past p.a x = p.a.length :=
  Nat.le_antisymm (past_le _ _) (s.final ▸ Within.nested u)

theorem Last.base (l : p.Last e) (s : Ok p) : e.base p.a=p.tip := by
  cases e with
  | start _ => exact l.1
  | slot x =>
    rcases l with ⟨rfl,_⟩|⟨m,_⟩
    · exact s.column.site_eq
    exact (show Slot p.a p.tip x from ⟨s.column,.inr m⟩).site_eq

theorem Last.live (l : p.Last e) (s : Ok p) : p.Live e := by
  have t : p.On p.tip := .inr rfl
  cases e with
  | start r => exact Or.inr l.1
  | slot x =>
    rcases l with ⟨rfl,f⟩|⟨v,_⟩
    · exact t.shut s (.inr ⟨rfl,f⟩)
    exact t.slot s v

theorem Ok.last (s : Ok p) : ∃ e, p.Last e := by
  cases k : p.shut with
  | true => exact ⟨.slot p.tip,.inl ⟨rfl,k⟩⟩
  | false =>
    have j := s.column.bound
    by_cases e : p.tip+1=p.a.length
    · exact ⟨.start p.tip,rfl,k,e⟩
    have q : Within p.a p.tip (p.a.length-1) := ⟨by omega,by rw [s.final]; omega⟩
    obtain ⟨x,h,l⟩ := q.child s.form.scope
    have n : p.a.length-1 < past p.a x := by
      rcases l with rfl|m
      · exact past_gt q.bound
      exact m.2
    exact ⟨.slot x,.inr ⟨h,k,Nat.le_antisymm (past_le _ _) (by omega)⟩⟩

end Frame
end BLBMS
