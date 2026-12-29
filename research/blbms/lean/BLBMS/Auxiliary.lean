import BLBMS.InitialQ
/-! Passing to the preceding completed auxiliary column. -/
namespace BLBMS.Ordinary
set_option autoImplicit false
variable {o : Ordinary} {x y z i j k n : Nat} {a b u : Graph} {F G : Nat → Nat}
  {p q : Frame}

namespace Base
variable (h : Base o)
include h


theorem safe_prefix (s : Same (o.pending k) a (o.pending k).length)
    (o' : Opening a (o.target k) (o.pending k).length) (g : Form a) :
    Safe a (o.pending k).length := by
  exact o'.safe g (s.clearPath (h.pending k).col.bound (h.paths h.exposed k))

theorem earlier (d : Built (o.pending (k+1)) b o.v G) :
    ∃ a F, Built (o.pending k) a o.v F ∧ Earlier a b F G (o.pending k).length := by
  have A : Same (o.pending k) (o.pending (k+1)) (o.pending k).length := by
    rw [h.hole]; exact h.track _
  have U : Opening (o.pending (k+1)) (o.target k) (o.pending k).length := by
    rw [h.hole]; exact (h.panel k).target
  exact d.before A.symm (h.keeps k).right (h.safe_prefix A U d.trace.source.toForm)

theorem prev_watch (d : Built (o.pending (k+1)) b o.v G)
    (w : Earlier a b F G (o.pending k).length)
    (t : Watch a o.r o.q (F (o.target k)) a.length) (g : Form a) :
    Watch b o.r o.q (G (o.target k)) (fence G (o.q+(k+1)*o.width)) := by
  rw [←h.hole,←w.size,←w.agree (h.pending k).col.bound]
  exact t.extend w.same g d.trace.result.toForm

theorem origin (d : Built (o.pending 0) b o.v G) :
    o.proto=b ∧ G (o.target 0)=o.t := by
  have l := h.len_pending 0
  simp only [Nat.zero_mul,Nat.add_zero] at l
  have e : o.pending 0=o.proto := pending_zero o (Nat.le_of_lt h.tv)
  exact ⟨e.symm.trans (d.full l),by simp [target,d.fixed h.tv]⟩

theorem observe (d : Built (o.pending k) b o.v G) :
    Watch b o.r o.q (G (o.target k)) b.length := by
  induction k generalizing b G with
  | zero =>
    obtain ⟨e,k⟩ := h.origin d
    rw [k,←e]; exact h.watch
  | succ k ih =>
    obtain ⟨a,F,V,W⟩ := h.earlier d
    have O := h.prev_watch d W (ih V) V.trace.result.toForm
    exact (h.built _ d).onward (h.pending k).paste h.done O h.qt
      h.old_ok.column h.old_ok.clear h.barrier

theorem screen (d : Built (o.pending (k+1)) b o.v G) :
    Screen o.proto b o.r o.q (G (o.target k)) (fence G (o.q+(k+1)*o.width))
      (G ∘ o.shift (k+1)) := by
  obtain ⟨a,F,V,W⟩ := h.earlier d
  exact (h.built _ d).across.screen_of d.trace.result
    (h.prev_watch d W (h.observe V) V.trace.result.toForm)

#print axioms Base.observe
end Base

end BLBMS.Ordinary
