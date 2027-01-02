import BLBMS.CutPosition
/-! A carried event occurs in the supplied prefix only before the pivot, or at the shared post root. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

variable {s p' q' : Frame} {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}
    {c : Bool}
namespace Weld
variable (A : Weld p s q i r l t m K L F c)
include A


theorem initial_part (v : p.Live e) (k : Stayed r l p.a K e.atV)
    (w : ¬TailEvent r K e) : Event.lt p.a e (.slot i) := by
  have d := (k.resolve_right (fun q => w (.inr q))).2
  have n := A.left.beginLt
  have g := (A.pivot.slot A.left.col).site_eq
  have h := (A.row_of k v).1
  have l := Nat.lt_of_le_of_lt (Event.base_le p.a e) d
  rcases A.col_pos h (v.row.col A.start) with u|u|u
  · exact .inl (by change _<site _ _; rwa [g])
  · refine .inr ⟨u.trans g.symm,?_⟩
    cases e with
    | start => trivial
    | slot x =>
      change site p.a x=r at u
      change x<_ at d
      change slotLt (site p.a x) x i
      rw [u]
      refine ⟨fun e => w (.inl (congrArg _ e)),?_⟩
      rcases A.pivot with ⟨v,_⟩|⟨v,_⟩
      · exact .inl v
      right; rwa [v]
  exact (Nat.not_le_of_lt l (A.src.lo u)).elim

theorem overlap (v : p.Live e) (k : Stayed r l p.a K e.atV)
    (w : s.Live (e.push F)) : Event.lt p.a e (.slot i) ∨ c=true ∧ e=.slot i := by
  by_cases h : TailEvent r K e
  · obtain ⟨b,t⟩ := A.exclusive w (A.new_tail h)
    exact .inr ⟨b,A.push_eq k (A.tail_stays A.pivot_tail)
      (by rw [t,Event.push,A.post_pivot b])⟩
  exact .inl (A.initial_part v k h)

theorem carried (_v : p.Live e) (k : Stayed r l p.a K e.atV) :
    (e.push F).atV < m ∨ L (e.push F).atV := by
  rw [Event.push_at]
  rcases k with h|d
  · exact .inl (A.old_small (.inl h) h.2)
  exact .inr (A.image d)

theorem enter_prefix (h : s.Live (.slot x)) (u : IsHead q.a x) (w : q.Enter x) :
    s.Enter x ∨ c=true ∧ x=m ∧ p.Enter i := by
  rcases A.fed_small h with l|⟨k,r⟩
  · have y := A.front_row (A.supply.live h) l
    change site q.a x ≤ t at y
    rw [u.site_eq] at y
    have f : x<t := by
      rcases Nat.eq_or_lt_of_le y with d|d
      · have n := u.at_owner A.finish.form.scope
        rw [d] at n
        have e := A.right.ends n l
        rcases A.far with v|v
        · exact v ▸ w.1
        exact (Nat.not_lt_of_ge (Nat.le_trans e (A.dst.lo v)) w.2).elim
      exact (A.supply.live h).1.to_left A.finish (by rw [u.site_eq]; exact d) A.new_on
        (by rw [u.site_eq]; exact u.at_owner A.finish.form.scope)
    have b := A.feed.valid.column.bound
    left
    exact (A.supply.same.key.within b).mp
      (show Within q.a x s.tip by rw [A.feed.apex]; exact w.right f A.new_on.le)
  obtain rfl := Event.slot.inj r
  right
  refine ⟨k,rfl,(A.enter ((A.post_cut k).symm ▸ (A.post k).2.2.2.2.1)).mp ?_⟩
  rwa [A.post_pivot k]

end Weld

#print axioms Weld.overlap
#print axioms Weld.enter_prefix
end BLBMS
