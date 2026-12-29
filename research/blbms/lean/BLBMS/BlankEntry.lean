import BLBMS.Children
/-! The directly enclosing head with its physical attachment in the preceding reading. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


namespace Frame.Blank

theorem outer (m : p.Blank) (s : p.Ok) (h : Special.Ready (specialData p.a)) :
    let a := specialData p.a
    ∃ q, Previous p q (.start p.tip) ∧ p.Enter a.e ∧ q.Live (.slot a.e) ∧
      IsHead q.a a.e ∧ ¬marked q.a a.e ∧ q.block a.e=a.parcel := by
  let a := specialData p.a
  have v : a.v=p.tip := by dsimp [a,specialData]; rw [m.size]; omega
  have e : p.Enter a.e := by unfold Enter; rw [←v]; exact h.attached
  have z := e.1
  obtain ⟨q,w,k,_⟩ := m.previous s (by omega)
  have t : q.a = a.proto := k.trans (congrArg (fun i => p.a.take i) v.symm)
  have l : q.Live (.slot a.e) := by
    refine w.all (e.visible s h.edge) (.inl ?_)
    exact Nat.lt_of_le_of_lt (site_le p.a a.e) z
  have d : IsHead q.a a.e := w.same.key.head l.2.2 h.edge
  have u : ¬marked q.a a.e := mt (w.same.mark l.2.2).mpr (s.clear _ e)
  refine ⟨q,w,e,l,d,u,?_⟩
  rw [block,t,h.pre.final,List.take_length,(h.pre.column.head h.pre.atRoot).site_eq,
    owner_equal h.pre.atRoot]
  rfl

theorem cut_back (m : p.Blank) (s : p.Ok) (t : Prefix b (canon (p.a.take p.tip))) :
    b=[] ∨ ∃ q, Previous p q (.start p.tip) ∧ (b=canon q.a ∨ Move b (canon q.a)) := by
  by_cases k : p.tip=0
  · have l := t.len
    rw [length_canon,k,List.take_zero,List.length_nil] at l
    exact .inl (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l))
  obtain ⟨q,w,h,_⟩ := m.previous s (Nat.pos_of_ne_zero k)
  exact .inr ⟨q,w,h.symm ▸ t.step_or_eq⟩

end Frame.Blank

#print axioms Frame.Blank.outer
#print axioms Frame.Blank.cut_back
end BLBMS
