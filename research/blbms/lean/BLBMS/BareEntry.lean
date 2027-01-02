import BLBMS.Children
import BLBMS.AuxEnd
/-! Every nontrivial child of a bare last head comes from a completed ordinary expansion. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Frame.Bare.branch (m : p.Bare x) (s : p.Ok) (v : Move b (canon p.a)) :
    (b=canon (p.beforeAt x).a ∨ Move b (canon (p.beforeAt x).a)) ∨
    ∃ o : Ordinary, o.Base ∧ p=o.input ∧ x=o.v ∧ ∃ k c,
      Complete (o.raw (k+1)) c ∧ Healthy c ∧ b=canon c := by
  rcases v with ⟨n,f⟩|h
  · obtain ⟨c,d,w,u⟩ := s.valid.child (m.expose s) f
    have e : p.a.length-1=x := by rw [m.2.2.2]; omega
    let o := ordinaryData p.a
    have a : o.Base :=
      ⟨ordinary_ready s.valid.2 (by rw [e]; exact m.2.1.kind),m.expose s,s.valid.1⟩
    have t : o.t=p.tip := (show o.t=owner p.a x by unfold o ordinaryData; simp [e]).trans
      (m.1.base_head s m.2.1)
    dsimp only [rawFS] at d
    have l : (cell p.a (p.a.length-1)).column=false := by rw [e]; exact m.2.1.kind
    by_cases g : (cell p.a (p.a.length-1)).depth=0
    · simp only [g,beq_self_eq_true,if_true] at d
      rw [e] at d
      rw [u,s.valid.2.finished_take d]
      exact .inl (.inl rfl)
    simp only [beq_eq_false_iff_ne.mpr g,l,Bool.false_eq_true,if_false] at d
    change Complete (o.raw n) c at d
    cases n with
    | zero =>
      rw [Ordinary.raw_zero] at d
      rw [u,a.form.finished_take d]
      have z : o.t<x := e ▸ a.tv
      exact .inl (Prefix.take_le p.a (Nat.le_of_lt z)).step_or_eq
    | succ k =>
      refine .inr ⟨o,a,?_,e.symm,k,c,d,w,u⟩
      have j := (m.1.heads s m.2.1).2.1
      rw [Ordinary.input,t,←j]
      rfl
  exact .inl (h.previous m.2.2.2).step_or_eq

theorem Frame.Bare.prev (m : p.Bare x) (s : p.Ok) :
    Previous p (p.beforeAt x) (.slot x) :=
  AtHead.prev ⟨s,m.2.1,m.1⟩

#print axioms Frame.Bare.branch
#print axioms Frame.Bare.prev
end BLBMS
