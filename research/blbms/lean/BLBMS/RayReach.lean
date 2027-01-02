import BLBMS.Guide
/-! Factor a partner through the first donor on a nontrivial ray. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {b c : Bool} {u : Nat}

theorem Ray.remote (s : Form a) (h : IsHead a x)
    (g : Ray a x r y b) (l : r < owner a x) (k : r ≠ parent a x) :
    r < parent a x ∧ IsHead a (dest a x) ∧ owner a (dest a x) = parent a x ∧
    (∃ c, Ray a (dest a x) r y c) ∧
    (b=true → marked a x ∧ Ray a (dest a x) r y true) := by
  have n : site a x ≠ r := by rw [h.site_eq]; omega
  obtain ⟨_,w,t,_⟩ := g.strip n
  have v := (s.link h).target
  have m := t.le_site s
  rw [v.site_eq] at m
  have d := v.head (fun e => k ((t.fromCol (e.symm ▸ v.col)).1.trans e))
  refine ⟨by omega,d,v.actual d,⟨w,t⟩,?_⟩
  rintro rfl
  exact (g.strong n).2

theorem Coherent.intermediate (s : Coherent a) (h : IsHead a x)
    (g : Ray a x r y b) (l : r < owner a x) (k : r ≠ parent a x)
    (m : i ∈ heads a (owner a x)) (p : i<x) (w : Ray a i r u true) :
    ∃ j, Ray a i (parent a x) j true ∧ j ∈ heads a (parent a x) ∧
      j < dest a x ∧ Ray a j r u true := by
  have d := g.remote s.toForm h l k
  obtain ⟨j,c,f,t⟩ := s.previous (Ray.direct s.toForm h) (h.ownerCol s.scope)
    (h.at_owner s.scope) m p
  obtain ⟨rfl,v⟩ := f.split_on s.toForm w (Nat.le_of_lt d.1)
  have a' := t.2 rfl
  exact ⟨j,f,f.finish.mem a'.1,f.finish.before (s.link h).target a' d.2.1,v⟩

theorem Coherent.partner_before (s : Coherent a) (h : IsHead a x)
    (m : i ∈ heads a (owner a x)) (p : i<x) (w : Ray a i (parent a x) u true) :
    Event.lt a (.slot u) (.slot (dest a x)) := by
  have o := h.ownerCol s.scope
  have e := (s.monotone (Slot.mk o (.inr m)) (h.slot s.scope)
    ⟨(Nat.ne_of_lt (head_mem m).1).symm,.inr p⟩ w (Ray.direct s.toForm h)).2 rfl
  exact .inr ⟨w.finish.site_eq.trans (s.link h).target.site_eq.symm,
    by change slotLt (site a u) _ _; rwa [w.finish.site_eq]⟩

theorem Coherent.previous_star (s : Coherent a) (h : IsHead a x) (g : ¬BoundLeft a x)
    (m : i ∈ heads a (owner a x)) (p : i<x) :
    ∃ j u, j ∈ heads a (owner a x) ∧ j<x ∧ i≤j ∧ Ray a j (parent a x) u true := by
  obtain ⟨j,t,n⟩ := next_before m (h.at_owner s.scope) p
  obtain ⟨u,c,f,d⟩ := s.next (h.ownerCol s.scope) n
  cases c
  · change u=dest a x at d
    exact (g ⟨_,n,d ▸ f⟩).elim
  exact ⟨j,u,n.1,n.2.2.1,t,f⟩

#print axioms Coherent.intermediate
#print axioms Coherent.previous_star
end BLBMS
