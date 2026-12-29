import BLBMS.Read
/-! A reading has a unique final event. Every visible event to its
left refers only to physically earlier data. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l u v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Event.lt.row (u : Event.lt a e f) : e.base a ≤ f.base a :=
  u.elim Nat.le_of_lt (fun v => Nat.le_of_eq v.1)

theorem Event.lt.not_swap (u : Event.lt a e f) : ¬ Event.lt a f e :=
  fun h => (u.trans h).ne rfl

namespace Frame
theorem Live.older (l : p.Live e) (s : Ok p) (v : p.On r) (h : e.base p.a < r) :
    e.atV < r := by
  cases e
  · exact h
  rename_i x
  rcases (l.position s).position with d|m
  · exact Nat.lt_of_le_of_lt (Nat.le_of_eq d) h
  exact l.row.to_left s h v m

theorem Last.max (k : p.Last f) (s : Ok p) (l : p.Live e) : ¬ Event.lt p.a f e := by
  rintro (m|⟨m,v⟩)
  · exact Nat.not_lt_of_ge (Nat.le_trans l.row.le (Nat.le_of_eq (k.base s).symm)) m
  have h := m.symm.trans (k.base s)
  cases e with
  | start r => cases f <;> contradiction
  | slot x =>
    change site p.a x=p.tip at h
    have u : Slot p.a p.tip x := h ▸ l.position s
    cases f with
    | start r =>
      obtain ⟨rfl,t,q⟩ := k
      rcases u.position with d|d
      · subst x
        have b := l.2.1 s.column.kind
        exact b.elim (fun a => Nat.not_le_of_lt (past_gt s.column.bound) a)
          (fun v => Bool.noConfusion (v.2.symm.trans t))
      have := (head_mem d).1
      have := u.bound
      omega
    | slot y =>
      change slotLt (site p.a y) y x at v
      rw [show site p.a y=p.tip from k.base s] at v
      rcases k with ⟨t,_⟩|⟨r,t,q⟩
      · exact v.1 t
      rcases u.position with d|d
      · subst x
        exact (l.2.1 s.column.kind).elim (fun a => Nat.not_le_of_lt (past_gt s.column.bound) a)
          (fun v => Bool.noConfusion (v.2.symm.trans t))
      have w := (head_mem d).1
      have z := head_disjoint r d (v.2.resolve_left (by omega))
      have := u.bound
      omega

theorem Last.cases (k : p.Last f) (s : Ok p) (l : p.Live e) :
    e=f ∨ Event.lt p.a e f := by
  rcases Event.trichotomy p.a e f with t|t|t
  · exact .inr t
  · exact .inl t
  exact (k.max s l t).elim

theorem Last.unique (k : p.Last f) (s : Ok p) (l : p.Last e) : e=f :=
  (k.cases s (l.live s)).resolve_right (l.max s (k.live s))

theorem Last.no_entry (k : p.Last (.slot x)) (s : Ok p) : ¬p.Enter x := by
  have l : p.tip ≤ x := Nat.le_trans (Nat.le_of_eq (k.base s).symm)
    (Event.base_le p.a (.slot x))
  exact fun m => Nat.not_lt_of_ge l m.1

theorem Live.before_site (l : p.Live (.slot x)) (s : Ok p)
    (u : p.On r) (m : site p.a x < r) :
    past p.a x ≤ r ∨ (IsHead p.a x ∧ p.Enter x) := by
  by_cases h : past p.a x ≤ r
  · exact .inl h
  have h := Nat.lt_of_not_ge h
  have v := l.older s u m
  change x < r at v
  rcases vertex l.2.2 with k|k
  · rw [k.site_eq] at m
    have q : p.On x := k.site_eq ▸ l.1
    exact (Nat.not_lt_of_ge (q.cross s u m (l.2.1 k.kind)) h).elim
  refine .inr ⟨k,?_⟩
  have g : Within p.a x r := ⟨v,h⟩
  rcases u with o|rfl
  · exact g.older o s.column.bound
  exact g

theorem Live.head_old (l : p.Live (.slot x)) (s : Ok p)
    (h : IsHead p.a x) (v : p.Live f) (m : Event.lt p.a (.slot x) f) :
    (∃ r, p.On r ∧ x ∈ heads p.a r ∧ r=f.base p.a ∧ past p.a x ≤ p.a.length) ∨
    past p.a x ≤ f.base p.a ∨ p.Enter x := by
  rcases m with d|⟨k,_⟩
  · exact .inr ((l.before_site s v.row d).imp_right And.right)
  exact .inl ⟨_,l.own h,h.at_owner s.form.scope,h.site_eq.symm.trans k,past_le _ _⟩

end Frame
end BLBMS
