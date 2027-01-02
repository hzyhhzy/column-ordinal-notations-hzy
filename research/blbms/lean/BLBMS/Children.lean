import BLBMS.Stub
import BLBMS.FeedTrim
/-! Separate truncations from successful positive expansions at the two terminal shapes. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Prefix.take_le (a : Graph) (l : i ≤ j) :
    Prefix (canon (a.take i)) (canon (a.take j)) := by
  refine ⟨i,?_⟩
  rw [cut_canon,cut,List.take_take,Nat.min_eq_left l]

theorem Short.previous (h : Short b (canon a)) (u : a.length=i+1) :
    Prefix b (canon (a.take i)) := by
  have k := h.1.full
  rw [cut_canon] at k
  have z := h.2
  rw [length_canon] at z
  exact k ▸ Prefix.take_le a (show b.length≤i by omega)

theorem Prefix.step_or_eq (h : Prefix b (canon a)) : b=canon a ∨ Move b (canon a) := by
  rcases Nat.eq_or_lt_of_le h.len with v|v
  · exact .inl (h.eq v (canon_idem _))
  exact .inr (.inr ⟨h,v⟩)

theorem Finished.finished_take (h : Finished a) (d : Complete (a.take i) b) : b = a.take i :=
  d.unique (Complete.of_done ((Clip.take _ _).finished h).2)

theorem Healthy.child (h : Healthy a) (u : Exposed a) (v : Next (canon a) i b) :
    ∃ c, Complete (rawFS a i) c ∧ Healthy c ∧ b=canon c := by
  have d := h.result v
  rwa [h.2.normalize,u.normal] at d

theorem Frame.Blank.exposed (m : p.Blank) (s : p.Ok) : Exposed p.a :=
  s.clear.exposed (IsCol.clear s.form s.column) m.size

theorem Frame.Blank.branch (m : p.Blank) (s : p.Ok) (v : Move b (canon p.a)) :
    Prefix b (canon (p.a.take p.tip)) ∨
    (Special.Ready (specialData p.a) ∧ ∃ k c,
      Complete ((specialData p.a).copies (k+1)) c ∧ Healthy c ∧ b=canon c) := by
  rcases v with ⟨n,f⟩|h
  · obtain ⟨c,d,w,u⟩ := s.valid.child (m.exposed s) f
    have e : p.a.length-1=p.tip := by rw [m.size]; omega
    dsimp only [rawFS] at d
    rw [e] at d
    by_cases g : (cell p.a p.tip).depth=0
    · simp only [g,beq_self_eq_true,if_true] at d
      rw [u,s.valid.2.finished_take d]
      exact .inl (.refl (canon_idem _))
    have k := special_ready s.valid.2 (m.exposed s) (by rwa [e]) (by rw [e]; exact s.column.kind)
    simp only [beq_eq_false_iff_ne.mpr g,Bool.false_eq_true,if_false,s.column.kind,
      if_true,Special.raw] at d
    cases y : n+(specialData p.a).extra with
    | zero =>
      rw [y,k.zero] at d
      have l := k.lt
      rw [show (specialData p.a).v=p.tip from e] at l
      rw [u,s.valid.2.finished_take d]
      exact .inl (Prefix.take_le p.a (Nat.le_of_lt l))
    | succ i =>
      rw [y] at d
      exact .inr ⟨k,i,c,d,w,u⟩
  exact .inl (h.previous m.size)

#print axioms Frame.Blank.branch
end BLBMS
