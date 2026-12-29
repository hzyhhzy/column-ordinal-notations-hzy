import BLBMS.Repeat
namespace BLBMS
set_option autoImplicit false

theorem special_outer {a : Graph} {i : Nat} (s : Form a) (h : IsCol a i)
    (l : (cell a i).depth ≠ 0) : IsHead a (owner a i) := by
  have k := (scope_at s.scope h.bound).1.resolve_left l
  refine ⟨Nat.lt_trans (scope_owner_lt s.scope h.bound l) h.bound,?_⟩
  have e := h.kind
  simp [Cell.column] at e ⊢
  omega

namespace Special

structure Ready (s : Special) : Prop where
  form : Finished s.a
  input : Exposed s.a
  len : s.a.length = s.v+1
  last : IsCol s.a s.v
  inner : (cell s.a s.v).depth ≠ 0
  out : s.e = owner s.a s.v

variable {s : Special}

def proto (s : Special) := s.a.take s.v
def slot (s : Special) := owner s.a s.e

theorem Ready.edge (q : Ready s) : IsHead s.a s.e := by
  rw [q.out]; exact special_outer q.form.toForm q.last q.inner

theorem Ready.attached (q : Ready s) : Within s.a s.e s.v := by
  rw [q.out]
  exact owner_within q.form.scope q.last.bound q.inner

theorem Ready.lt (q : Ready s) : s.e < s.v := q.attached.1

theorem Ready.pre (q : Ready s) : Block s.proto s.slot s.e := by
  have v := q.last.bound
  have u : s.proto.length = s.v := by simp [proto,Nat.min_eq_left (Nat.le_of_lt v)]
  have h := q.edge
  have c := Clip.take s.a s.v
  have t := q.attached
  have m := h.attached q.form.scope
  have d := q.lt
  have L : s.e < s.proto.length := by omega
  have z : ¬marked s.a s.e := by
    intro e
    have := q.input h.bound e
    have := t.2
    have := q.len
    omega
  exact ⟨(c.coherent q.form.toCoherent),
    c.col (Nat.lt_trans m.1 L) (h.ownerCol q.form.scope),
    (c.mem L).mp (h.at_owner q.form.scope),past_take _ _ _ (Nat.le_of_lt t.2),
    fun v => z (c.weak L v)⟩

theorem Ready.proto_len (q : Ready s) : s.proto.length = s.v := by
  simp [proto,q.len]

theorem Ready.width_pos (q : Ready s) : 0 < s.width :=
  Nat.sub_pos_of_lt q.lt

theorem Ready.block (_q : Ready s) (n : Nat) :
    s.block n = (s.proto.drop s.e).map (bump s.e (n*s.width)) := by
  rw [Special.block,proto,part,List.drop_take]
  rfl

theorem Ready.copy_len (q : Ready s) (n : Nat) :
    (s.copies n).length = s.e+n*s.width := by
  induction n with
  | zero =>
    simp [copies,Nat.min_eq_left (Nat.le_of_lt q.edge.bound)]
  | succ n ih =>
    rw [copies_succ,List.length_append,ih,q.block,List.length_map,List.length_drop,q.proto_len]
    rw [Nat.succ_mul,width]
    omega

theorem Ready.zero (_q : Ready s) : s.copies 0 = s.a.take s.e := by simp [copies]

theorem Ready.one (q : Ready s) : s.copies 1 = s.proto := by
  rw [copies_succ,q.zero,q.block]
  have m : bump s.e (0*s.width) = id := by
    funext z
    unfold bump; split <;> simp
  have k : s.proto.take s.e = s.a.take s.e := by
    rw [proto,List.take_take,Nat.min_eq_left (Nat.le_of_lt q.lt)]
  rw [m,List.map_id,← k,List.take_append_drop]

theorem Ready.grow (q : Ready s) (n : Nat) :
    s.copies (n+1) = addBlock s.proto (s.copies n) s.e (n*s.width) := by
  rw [copies_succ,q.block]
  rfl

theorem Ready.repeat (q : Ready s) (n : Nat) :
    Repeat s.proto (s.copies (n+1)) s.slot s.e := by
  induction n with
  | zero => rw [q.one]; exact q.pre.first
  | succ n ih =>
    rw [q.grow]
    exact ih.step (q.copy_len _)

theorem Ready.fit (q : Ready s) (n : Nat) :
    Paste s.proto (s.copies (n+2)) s.slot s.e s.slot ((n+1)*s.width) 0
      (leap s.e ((n+1)*s.width)) := by
  rw [q.grow]
  exact (q.repeat n).paste (q.copy_len _)

theorem Ready.copies (q : Ready s) (n : Nat) : Coherent (s.copies n) := by
  cases n with
  | zero =>
    rw [q.zero]
    exact (Clip.take _ _).coherent q.form.toCoherent
  | succ n => exact (q.repeat n).current

theorem Ready.raw (q : Ready s) (n : Nat) : Coherent (s.raw n) := q.copies _

end Special

theorem special_ready {a : Graph} (s : Finished a) (k : Exposed a)
    (v : (cell a (a.length-1)).depth ≠ 0) (p : (cell a (a.length-1)).column) :
    Special.Ready (specialData a) := by
  have l : 0 < a.length := Nat.lt_of_not_ge fun w =>
    v (by rw [show a=[] from List.length_eq_zero_iff.mp (by omega)]; rfl)
  exact ⟨s,k,show a.length=a.length-1+1 by omega,
    ⟨show a.length-1 < a.length by omega,p⟩,v,rfl⟩

end BLBMS
