import BLBMS.Snapshot
/-! The original auxiliary column, after removing the final bare head. -/
namespace BLBMS.Ordinary
set_option autoImplicit false
variable {o : Ordinary} {x y z i j k n : Nat} {a b u : Graph} {F G : Nat → Nat}
  {p q : Frame}


def front (o : Ordinary) : Frame := ⟨o.proto,o.t,false⟩
def input (o : Ordinary) : Frame := ⟨o.a,o.t,false⟩
def pivot (o : Ordinary) := dest o.a o.v

structure Base (o : Ordinary) : Prop extends Ready o where
  exposed : Exposed o.a
  sound : Sound o.a

namespace Ready
variable (h : Ready o)
include h

theorem rv : o.r<o.v := Nat.lt_trans h.rt h.tv
theorem qv : o.q<o.v := Nat.lt_of_le_of_lt h.qt h.tv

theorem init : Same o.proto (o.pending k) o.proto.length := by
  rw [h.proto_len]; exact h.prefix.symm.trans (h.keeps k)

theorem pivot_lt : o.pivot<o.t := by
  rw [←h.own]; exact (h.form.link h.last).pastTarget

theorem cases_q : (o.pivot=o.r ∧ o.q=past o.proto o.r ∧ past o.proto o.r≤o.t) ∨
    (o.pivot≠o.r ∧ o.q=o.pivot ∧ o.q ∈ heads o.proto o.r ∧ o.q<o.t) := by
  rcases h.alts with ⟨u,v,w⟩|⟨u,v,r,w⟩
  · have E := h.prefix.key.past_eq (v ▸ h.qv)
    exact .inl ⟨u,v.trans E,by omega⟩
  exact .inr ⟨u,v,(h.prefix.key.mem h.qv).mp r,w⟩

theorem barrier : Barrier o.proto o.r o.q o.t := by
  intro x t
  have V := (head_within t).bound
  rw [h.proto_len] at V
  have X := (h.prefix.key.mem V).mpr t
  have B := Ray.direct h.form.toForm h.last
  rw [h.par] at B
  obtain ⟨z,c,u,d⟩ := h.form.previous B h.tcol h.hmem X V
  refine ⟨z,c,h.prefix.ray h.form.toForm u V,?_⟩
  rcases h.cases_q with ⟨_,k,_⟩|⟨f,k,_⟩
  · exact .inl k
  change dest o.a o.v ≠ o.r at f
  change o.q=dest o.a o.v at k
  right
  rw [k]
  rcases d.1 with j|j
  · exact ⟨Nat.le_of_eq j,j.symm ▸ f,fun t => (d.2 t).2.resolve_left f⟩
  exact ⟨Nat.le_of_lt (j.2.resolve_left f),j.1,fun _ => j.2.resolve_left f⟩

theorem watch : Watch o.proto o.r o.q o.t o.proto.length := by
  rintro y m h' i j ⟨x,t⟩
  obtain ⟨z,c,U,_⟩ := h.barrier m
  obtain ⟨rfl,_⟩ := U.split_on h.done.toForm t (Nat.le_of_lt j)
  rw [h.proto_len] at h'
  exact ⟨_,h.root_lt ((h.prefix.key.mem h').mpr m) h'
    (h.prefix.symm.ray h.done.toForm U h'),U⟩

end Ready
namespace Base
variable (h : Base o)
include h

theorem old_ok : o.front.Ok :=
  ⟨⟨h.cover h.sound h.exposed,h.done⟩,h.prefix.key.col h.tv h.tcol,
    past_take _ _ _ (Nat.le_of_lt (head_mem h.hmem).2.1),
    fun _ g => h.clearBase h.exposed g⟩

theorem on : o.front.On o.r :=
  .inl (show o.r ∈ visible o.proto o.t by rw [←h.prefix.key.vis h.tv]; exact h.vis)

theorem closing (w : o.q=past o.proto o.r) : o.front.Closed o.r :=
  .inl (w ▸ h.qt)

theorem panel (k : Nat) :
    Panel o.proto (o.pending (k+1)) o.r o.q (o.target k) ((k+1)*o.width)
      ((k+1)*o.dropDepth) (o.shift (k+1)) := by
  have p := h.pending k
  refine p.paste.panel (h.on.clear h.old_ok) ?_ (fun _ => p.carried)
  intro z x
  exact (h.track k).clearPath p.paste.target.beginLt (h.paths h.exposed k) x

theorem built (k : Nat) (r : Built (o.pending (k+1)) b o.v G) :
    Overlay o.proto (o.pending (k+1)) b o.r o.q (o.target k) ((k+1)*o.width)
      ((k+1)*o.dropDepth) (o.shift (k+1)) G :=
  ⟨h.panel k,r.trace,r.toFreeze.down (Nat.le_of_lt h.qv)⟩

end Base

end BLBMS.Ordinary
