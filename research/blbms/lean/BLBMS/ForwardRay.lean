import BLBMS.RayReach
/-! Remaining facts about positions before and after an insertion. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {b c : Bool} {u : Nat}

theorem Coherent.to_right (s : Coherent a) (h : IsHead a x)
    (m : i ∈ heads a (owner a x)) (p : i ≤ x) :
    ∃ j b, Ray a i (parent a x) j b ∧
      (j = dest a x ∨ Event.lt a (.slot j) (.slot (dest a x))) := by
  have k := Ray.direct s.toForm h
  rcases Nat.eq_or_lt_of_le p with rfl|l
  · exact ⟨_,_,k,.inl rfl⟩
  obtain ⟨j,c,g,w⟩ := s.previous k (h.ownerCol s.scope) (h.at_owner s.scope) m l
  refine ⟨j,c,g,w.1.imp_right (fun t => .inr ⟨?_,?_⟩)⟩
  · exact g.finish.site_eq.trans (s.link h).target.site_eq.symm
  change slotLt (site a j) _ _
  rwa [g.finish.site_eq]

theorem Frame.Live.leftOf (m : p.Live e) (s : p.Ok) (h : IsHead p.a x)
    (l : Event.lt p.a e (.slot x)) :
    Event.lt p.a e (.start (owner p.a x)) ∨ e = .start (owner p.a x) ∨
    ∃ j, e = .slot j ∧ j ∈ heads p.a (owner p.a x) ∧ j<x := by
  rcases l with d | ⟨v,k⟩
  · exact .inl (.inl (by change _ < site _ _ at d; rwa [h.site_eq] at d))
  change _=site _ _ at v
  rw [h.site_eq] at v
  cases e with
  | start => exact .inr (.inl (congrArg _ v))
  | slot j =>
    change site p.a j = _ at v
    change slotLt (site p.a j) j x at k
    rw [v] at k
    have o := m.position s
    rw [v] at o
    exact .inr (.inr ⟨_,rfl,o.mem k.1,o.before (h.slot s.form.scope) k h⟩)

theorem Frame.Live.afterSlot (_m : p.Live (.slot x)) (s : p.Ok)
    (h : IsHead p.a x) (f : p.Live e) (l : Event.lt p.a (.slot x) e) :
    Event.lt p.a (.slot x) (.start (e.base p.a)) ∨
    e=.slot (owner p.a x) ∨ ∃ j, e=.slot j ∧ j ∈ heads p.a (owner p.a x) ∧ x<j := by
  rcases l with d|⟨v,k⟩
  · exact .inl (.inl d)
  change site p.a x = _ at v
  rw [h.site_eq] at v
  cases e with
  | start => exact k.elim
  | slot y =>
    change slotLt (site p.a x) x y at k
    rw [h.site_eq] at k
    have r := f.position s
    change _=site _ _ at v
    rw [←v] at r
    rcases r.position with b|j
    · exact .inr (.inl (congrArg _ b))
    exact .inr (.inr ⟨_,rfl,j,k.2.resolve_left (Nat.ne_of_gt (head_mem j).1)⟩)

#print axioms Frame.Live.leftOf
#print axioms Frame.Live.afterSlot
end BLBMS
