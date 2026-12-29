import BLBMS.Special

namespace BLBMS
set_option autoImplicit false

variable {a : Graph} {x y z t r u v : Nat} {b : Bool}

theorem Coherent.prior_iff (s : Coherent a) (p : IsCol a t)
    (h : x ∈ heads a t) (k : y ∈ heads a t)
    (l : Ray a x r u true) (m : Ray a y r v true) : x<y ↔ slotLt r u v := by
  constructor
  · intro q
    exact (s.monotone ⟨p,.inr h⟩ ⟨p,.inr k⟩
      ⟨(Nat.ne_of_lt (head_mem h).1).symm,.inr q⟩ l m).2 rfl
  intro q
  rcases Nat.lt_trichotomy x y with e|rfl|e
  · exact e
  · exact (q.ne (l.unique s.toForm m).1).elim
  exact (q.asymm ((s.monotone ⟨p,.inr k⟩ ⟨p,.inr h⟩
    ⟨(Nat.ne_of_lt (head_mem k).1).symm,.inr e⟩ m l).2 rfl)).elim

theorem Finished.last_partner (s : Finished a) (p : IsCol a t)
    (h : NextHead a t x y) (j : Ray a x (parent a y) z true)
    (k : dest a y ∈ heads a (parent a y)) :
    NextHead a (parent a y) z (dest a y) := by
  have H := p.head h.2.1
  have R := Ray.direct s.toForm H
  have Z := j.targetHead s.toForm (p.head h.1)
  have T := j.finish
  have U := T.mem (T.lt_end Z).1
  have L := (s.monotone ⟨p,.inr h.1⟩ ⟨p,.inr h.2.1⟩
    ⟨(Nat.ne_of_lt (head_mem h.1).1).symm,.inr h.2.2.1⟩ j R).2 rfl
  refine ⟨U,k,T.before R.finish L (T.col.head k),?_⟩
  intro i g e
  apply Nat.le_of_not_gt
  intro d
  have M := s.bridge H (x:=i) (r:=parent a y)
    ⟨T.col,.inr g⟩ R ⟨(Nat.ne_of_lt (head_mem g).1).symm,.inr d⟩
  rw [owner_equal h.2.1] at M
  obtain ⟨w,f,q⟩ := M
  have E := (s.prior_iff p h.1 w j q).mpr ⟨L.1,.inr e⟩
  exact Nat.not_le_of_lt f (h.2.2.2 _ w E)

theorem Finished.shared (s : Finished a) (p : IsCol a t)
    (h : NextHead a t x y) (k : dest a y ∈ heads a (parent a y)) : Seam a x (dest a y) := by
  have H := p.head h.2.1
  obtain ⟨z,b,f,g⟩ := s.next p h
  cases b with
  | false =>
    change z=dest a y at g
    subst z
    have V := Ray.direct s.toForm ((H.parentCol s.scope).head k)
    exact ⟨_,false,f.thenRay V,rfl⟩
  | true =>
    obtain ⟨z,c,v,w⟩ := s.next (H.parentCol s.scope) (s.last_partner p h f k)
    exact ⟨_,_,f.thenRay v,w⟩

theorem Seam.bounded (s : Form a) (h : Seam a x y) (e : IsHead a y) :
    ∃ z b, Ray a x (parent a y) z b ∧ z < owner a y ∧
      (if b then slotLt (parent a y) z (dest a y) else z=dest a y) := by
  obtain ⟨z,b,f,g⟩ := h
  refine ⟨z,b,f,?_,g⟩
  cases b with
  | false =>
    change z=dest a y at g
    rw [g]; exact (s.link e).pastTarget
  | true => exact Nat.lt_of_lt_of_le (past_gt f.finish.bound) (s.past_earlier e f.finish g)

namespace Ordinary

structure Ready (o : Ordinary) : Prop where
  form : Finished o.a
  len : o.a.length=o.v+1
  last : IsHead o.a o.v
  own : owner o.a o.v=o.t
  par : parent o.a o.v=o.r
  pivot : o.q=if dest o.a o.v=o.r then past o.a o.r else dest o.a o.v

variable {o : Ordinary}

def proto (o : Ordinary) := o.a.take o.v

def dropDepth (o : Ordinary) := (cell o.a o.t).depth - (cell o.a o.r).depth
def dropAddr (o : Ordinary) := height o.a o.t - height o.a o.r
def target (o : Ordinary) (k : Nat) := o.t + k*o.width

theorem Ready.proto_len (h : Ready o) : o.proto.length=o.v := by simp [proto,h.len]

theorem Ready.tv (h : Ready o) : o.t < o.v := by
  rw [←h.own]; exact (h.last.attached h.form.scope).1

theorem Ready.rt (h : Ready o) : o.r < o.t := by
  rw [←h.own,←h.par]; exact h.last.parent_lt h.form.scope

theorem Ready.tcol (h : Ready o) : IsCol o.a o.t := h.own ▸ h.last.ownerCol h.form.scope
theorem Ready.rcol (h : Ready o) : IsCol o.a o.r := h.par ▸ h.last.parentCol h.form.scope
theorem Ready.hmem (h : Ready o) : o.v ∈ heads o.a o.t := h.own ▸ h.last.at_owner h.form.scope

theorem Ready.vis (h : Ready o) : o.r ∈ visible o.a o.t := by
  rw [←h.par,←h.own]
  exact (root_address h.form.scope h.last.bound h.last.kind).1

theorem Ready.addr (h : Ready o) : (cell o.a o.v).addr=height o.a o.r := by
  rw [←h.par]; exact (root_address h.form.scope h.last.bound h.last.kind).2.symm

theorem Ready.slot (h : Ready o) : Slot o.a o.r (dest o.a o.v) := by
  rw [←h.par]; exact (h.form.link h.last).target

theorem Ready.alts (h : Ready o) :
    (dest o.a o.v=o.r ∧ o.q=past o.a o.r ∧ o.q≤o.t) ∨
    (dest o.a o.v≠o.r ∧ o.q=dest o.a o.v ∧ o.q ∈ heads o.a o.r ∧ o.q<o.t) := by
  rw [h.pivot]
  split
  · rename_i e
    refine .inl ⟨e,rfl,?_⟩
    rw [←h.par,←h.own]
    exact (h.form.link h.last).closed (e.trans h.par.symm)
  rename_i e
  refine .inr ⟨e,rfl,h.slot.mem e,?_⟩
  rw [←h.own]
  exact (h.form.link h.last).pastTarget

theorem Ready.qt (h : Ready o) : o.q≤o.t :=
  h.alts.elim (fun v => v.2.2) fun v => Nat.le_of_lt v.2.2.2

theorem Ready.rq (h : Ready o) : o.r<o.q := by
  rcases h.alts with ⟨_,p,_⟩|⟨_,_,m,_⟩
  · rw [p]; exact past_gt h.rcol.bound
  exact (head_mem m).1

theorem Ready.width_pos (h : Ready o) : 0 < o.width :=
  Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt h.qt h.tv)

theorem Ready.opening (h : Ready o) : Opening o.a o.r o.q := by
  have V := h.vis
  have K := h.qt
  have F := h.tv
  have L := h.len
  have U := h.rq
  refine ⟨h.rcol,U,by omega,?_,?_,?_⟩
  · rcases h.alts with ⟨_,p,_⟩|⟨_,_,m,_⟩
    · exact Nat.le_of_eq p
    exact Nat.le_of_lt (head_mem m).2.1
  · intro g
    rcases h.alts with ⟨_,p,_⟩|⟨_,_,m,_⟩
    · rw [p] at g ⊢
      exact Nat.le.step (past_depth g)
    exact Nat.le_of_eq (head_mem m).2.2
  intro x k b
  rcases Nat.lt_or_ge o.t x with e|e
  · have D := (head_within h.hmem).right e (by omega : x ≤ o.v)
    have := visible_depth V
    have := D.depth
    omega
  exact (visible_mem.mp V).2.2 _ (by omega) e

theorem Ready.prefix (h : Ready o) : Same o.a o.proto o.v := by
  have s := Same.cut o.a o.v
  change Same o.a o.proto o.proto.length at s
  rwa [h.proto_len] at s

theorem Ready.done (h : Ready o) : Finished o.proto :=
  (Clip.take _ _).finished h.form

theorem Ready.start (h : Ready o) : Opening o.proto o.r o.q :=
  h.opening.truncate (Nat.le_trans h.qt (Nat.le_of_lt h.tv))

end Ordinary

theorem ordinary_ready {a : Graph} (s : Finished a)
    (q : (cell a (a.length-1)).column=false) : Ordinary.Ready (ordinaryData a) := by
  have h : 0<a.length := Nat.lt_of_not_ge fun u => by
    have := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero u)
    subst a; contradiction
  refine ⟨s,show a.length=a.length-1+1 by omega,⟨show a.length-1<a.length by omega,q⟩,rfl,rfl,?_⟩
  simp [ordinaryData,dest]

end BLBMS
