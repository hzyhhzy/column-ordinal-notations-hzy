import BLBMS.Gate
/-! Removing the new empty column retains the preceding closing
event, or the bare root through which the column was entered. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

namespace Frame

theorem Live.downward (m : p.Live e) (s : Ok p) (k : p.Live f)
    (v : f=e ∨ Event.lt p.a f e) : (p.trim e).Live f :=
  v.elim (fun t => t.symm ▸ (m.terminal s).live (m.project s))
    ((m.restrict s).earlier (m.terminal s) k)

namespace Gate
variable (G : p.Gate r) (s : Ok p)
include G s

theorem active : p.Live (.slot r) := by
  have u : On p (site p.a r) := .inl (G.next s).1
  cases G with
  | side m h _ =>
    rw [m.site_eq] at u
    exact u.shut s (.inl (Nat.le_of_eq h))
  | down m h k v =>
    rw [m.site_eq] at u
    exact u.slot s (m.at_owner s.form.scope)

theorem edge : p.Edge (.slot r) = p.tip := by
  cases G with
  | side m h _ => exact (edge_end p m).trans h
  | down m h k v =>
    have g := owner_within s.form.scope s.column.bound v
    rw [k] at g
    exact (edge_enter m g).trans h

theorem all (n : p.Live f) (v : f.base p.a < p.tip) :
    f=.slot r ∨ Event.lt p.a f (.slot r) := by
  have a := G.next s
  have l := a.2 _ (n.row.resolve_right (Nat.ne_of_lt v))
  rcases Nat.eq_or_lt_of_le l with k|k
  · cases f with
    | start => exact .inr (.inr ⟨k,trivial⟩)
    | slot y =>
      change site p.a y=site p.a r at k
      by_cases t : y=r
      · exact .inl (congrArg _ t)
      refine .inr (.inr ⟨k,?_⟩)
      change slotLt (site p.a y) y r
      rw [k]
      cases G with
      | side m h _ => rw [m.site_eq]; exact ⟨t,.inl rfl⟩
      | down m h d w =>
        have j := owner_within s.form.scope s.column.bound w
        rw [d] at j
        have b := (m.attached s.form.scope).trans j
        have g : y ≠ site p.a r := by
          intro R
          rw [R,m.site_eq] at n
          have B := n.2.1 (m.ownerCol s.form.scope).kind
          exact B.elim (fun l => Nat.not_lt_of_ge l b.2) fun v => Nat.ne_of_lt b.1 v.1
        have l := n.older s (.inr rfl) v
        change y<p.tip at l
        exact ⟨g,.inr (by omega)⟩
  exact .inr (.inl k)

theorem previous (m : p.Blank) : Previous p (p.trim (.slot r)) (.start p.tip) := by
  have j := G.active s
  have o := j.project s
  have v := j.terminal s
  refine ⟨j.restrict s,m.last,?_,?_,?_⟩
  · intro t
    have b : p.tip ≤ site p.a r := t.row.le
    exact Nat.not_le_of_lt (visible_mem.mp (G.next s).1).1 b
  · intro f w l
    apply j.downward s w
    apply G.all s w
    rcases l with l|⟨_,g⟩
    · exact l
    cases f <;> contradiction
  intro f w
  rw [v.unique o w]

theorem remove : (p.trim (.slot r)).a = p.a.take p.tip := by
  rw [trim,G.edge s]

theorem result : (p.trim (.slot r)).shut=true ∨
    ((p.trim (.slot r)).Bare r ∧ owner p.a p.tip=r ∧ p.Enter r) := by
  have j := G.active s
  have k := j.terminal s
  have u := (j.size s).trans (G.edge s)
  cases G with
  | side h _ _ => exact .inl h.kind
  | down h l d w =>
    have a := owner_within s.form.scope s.column.bound w
    rw [d] at a
    have t := (j.restrict s).same
    have z : r<(p.trim (.slot r)).a.length := by omega
    exact .inr ⟨⟨k,t.key.head z h,fun x => s.clear _ a ((t.mark z).mpr x),
      u.trans l.symm⟩,d,a⟩
end Gate

theorem Blank.first (m : p.Blank) (s : Ok p) (h : p.tip=0) (v : p.Live e) :
    e=.start p.tip :=
  (m.live_iff s v).resolve_right (by omega)

theorem Blank.previous (m : p.Blank) (s : Ok p) (h : 0<p.tip) :
    ∃ q, Previous p q (.start p.tip) ∧ q.a = p.a.take p.tip ∧
      (q.shut=true ∨ ∃ x, q.Bare x ∧ owner p.a p.tip=x ∧ p.Enter x) := by
  obtain ⟨x,w⟩ := s.gate h
  exact ⟨_,w.previous s m,w.remove s,(w.result s).imp_right fun v => ⟨_,v⟩⟩

#print axioms Blank.previous
end Frame
end BLBMS
