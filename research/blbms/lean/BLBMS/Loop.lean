import BLBMS.Pending

namespace BLBMS.Ordinary
set_option autoImplicit false
variable {o : Ordinary} {k x y z j : Nat}

theorem Ready.scale (h : Ready o) (k : Nat) :
    (cell (o.pending k) (o.target k)).depth =
    (cell o.proto o.r).depth + (k+1)*o.dropDepth := by
  have R := Nat.lt_trans h.rt h.tv
  rw [target,h.cell_pending k h.qt h.tv,moved_depth,← h.prefix.eq R,Nat.succ_mul,dropDepth]
  have := visible_depth h.vis
  omega

theorem Ready.track (h : Ready o) (k : Nat) :
    Same (o.pending k) (o.pending (k+1)) (o.q+(k+1)*o.width) := by
  rw [←h.hole k,h.add]
  exact Same.leftArg _ _

theorem Ready.change (h : Ready o) (k : Nat) (l : o.q ≤ x) (p : x < o.proto.length) :
    (cell (o.pending (k+1)) (x+(k+1)*o.width)).depth =
      (cell o.proto x).depth + (k+1)*o.dropDepth := by
  rw [h.proto_len] at p
  rw [h.next_cell _ l p,moved_depth,h.prefix.eq p]

theorem Pending.mount (p : Pending o k) :
    Mount o.proto (o.pending (k+1)) o.r o.q (o.target k) ((k+1)*o.width)
      ((k+1)*o.dropDepth) := by
  have h := p.toReady
  have A := h.track k
  have B := h.hole k
  have v : o.target k < o.q+(k+1)*o.width := Nat.lt_of_lt_of_le p.col.bound (Nat.le_of_eq B)
  have e := h.scale k
  rw [A.key.depth v] at e
  refine ⟨p.start,?_,by rw [h.len_pending,h.proto_len],e,fun _ u v => h.change k u v⟩
  apply Opening.extend A B p.col (p.terminal.trans B)
  · intro u
    have W : o.q < o.proto.length := by rw [h.proto_len]; exact Nat.lt_of_le_of_lt h.qt h.tv
    rw [e,h.change k (Nat.le_refl _) W]
    have := h.start.first W
    omega
  intro i U K
  rw [e]
  rw [h.len_pending] at K
  let d := (k+1)*o.width
  have l : o.q ≤ i-d := by unfold d; omega
  have t : i-d < o.proto.length := by rw [h.proto_len]; unfold d; omega
  rw [show i = (i-d)+d by unfold d; omega,h.change k l t]
  exact Nat.add_le_add_right (h.start.floor l t) _

theorem Pending.trans (p : Pending o k) :
    Transport o.proto (o.pending (k+1)) o.r o.q (o.target k) ((k+1)*o.width)
      ((k+1)*o.dropDepth) (o.shift (k+1)) := by
  have h := p.toReady
  have q := h.track k
  have N := Nat.lt_of_lt_of_le p.col.bound (Nat.le_of_eq (h.hole k))
  have A := h.rq
  have V : o.q ≤ o.v := Nat.le_trans h.qt (Nat.le_of_lt h.tv)
  have B := Nat.le_of_lt (visible_mem.mp p.visible).1
  refine ⟨⟨p.mount,(h.prefix.symm.trans (h.keeps _)).down V,B,fun _ u => shift_early _ _ u,
    shift_base _ _,fun _ u => h.shift_late _ u,?_,?_⟩,
    .inr (by rw [← q.key.vis N]; exact p.visible),h.done.toForm⟩
  · intro x g u
    have X := (h.prefix.key.mem (by omega : x < o.v)).mpr g
    rw [shift_old _ _ (head_mem X).1 u]
    obtain ⟨m,v,w⟩ := h.partner X u
    have j := (p.row (head_mem m).1 v).mpr m
    have k' := (head_within j).bound
    rw [h.hole k] at k'
    exact ⟨(q.key.mem k').mp j,k',q.ray p.coherent.toForm (p.star m v w) k'⟩
  intro x y M D l u
  rw [shift_old _ _ (head_mem M).1 (by omega),shift_old _ _ (head_mem D).1 u]
  obtain ⟨U,_,f⟩ := h.prefix_partner M (by omega)
  obtain ⟨W,_,g⟩ := h.prefix_partner D u
  have := (h.form.prior_iff h.tcol U W f g).mpr
    ⟨(Nat.ne_of_lt (head_mem M).1).symm,.inr l⟩
  omega

theorem Pending.base (p : Pending o k) :
    (o.pending (k+1)).take (o.q+(k+1)*o.width) = o.pending k := by
  rw [←p.hole,p.add]
  simp

theorem Pending.raised (p : Pending o k) :
    height (o.pending (k+1)) (o.target k) =
    height o.proto o.r + (k+1)*o.dropAddr := by
  have h := p.toReady
  have u := Nat.lt_trans h.rt h.tv
  have v := (h.track k).key.vis (Nat.lt_of_lt_of_le p.col.bound (Nat.le_of_eq (h.hole k)))
  rw [←show height (o.pending k) (o.target k) =
    height (o.pending (k+1)) (o.target k) from congrArg List.length v,p.level]
  rw [show height o.proto o.r = height o.a o.r from congrArg List.length (h.prefix.key.vis u).symm,
    Nat.succ_mul,dropAddr]
  have : height o.a o.r < height o.a o.t := visible_lt h.vis
  omega

theorem Pending.carried (p : Pending o k) (u : o.q ≤ x) (e : IsHead o.proto x) :
    Carried o.proto (o.pending (k+1)) o.r (o.target k) ((k+1)*o.width) x
      (o.shift (k+1)) := by
  have h := p.toReady
  have N := Nat.lt_trans h.rt h.tv
  have B := e.bound
  rw [h.proto_len] at B
  have v := h.prefix.eq B
  have R := h.addr
  rw [height,h.prefix.key.vis N] at R
  have S : (BLBMS.visible o.a o.t).length - (cell o.a o.v).addr = o.dropAddr := by
    rw [h.addr]; rfl
  have M : height (o.pending (k+1)) (o.target k) - height o.proto o.r = (k+1)*o.dropAddr := by
    rw [p.raised]; omega
  have q : cell (o.pending (k+1)) (x+(k+1)*o.width) =
      ⟨(cell o.proto x).depth+(k+1)*o.dropDepth,
       if height o.proto o.r ≤ (cell o.proto x).addr then
         (cell o.proto x).addr+(k+1)*o.dropAddr else (cell o.proto x).addr,
       (cell o.proto x).star,o.shift (k+1) (cell o.proto x).goal⟩ := by
    rw [h.next_cell k u B,v,move,carry,if_neg (Nat.succ_ne_zero _),e.kind,S,R]
    rfl
  exact ⟨by rw [Updated,q,M],by rw [dest,q]; rfl,by rw [q]⟩

theorem Pending.old_head (p : Pending o k) (g : x < o.q+(k+1)*o.width)
    (m : x ∈ heads (o.pending (k+1)) (o.target k)) :
    ∃ z, z ∈ heads o.a o.t ∧ z < o.v ∧ x = z+k*o.width := by
  have R := (head_mem m).1
  rw [target] at R
  rw [← (p.track k).key.mem g] at m
  rw [← p.hole k,p.len_pending] at g
  let z := x-k*o.width
  have u : o.t < z := by unfold z; omega
  have v : z < o.v := by unfold z; omega
  have w : x = z+k*o.width := by unfold z; omega
  exact ⟨z,(p.row u v).mp (w ▸ m),v,w⟩

theorem Pending.adj (p : Pending o k) (g : x < o.q+(k+1)*o.width)
    (m : NextHead (o.pending (k+1)) (o.target k) x (o.q+(k+1)*o.width)) :
    ∃ z, NextHead o.a o.t z o.v ∧ x = z+k*o.width := by
  obtain ⟨z,u,v,w⟩ := p.old_head g m.1
  refine ⟨z,⟨u,p.hmem,v,?_⟩,w⟩
  intro j J U
  apply Nat.le_of_not_gt
  intro a
  have K := (p.row (head_mem J).1 a).mpr J
  have W := (head_within K).bound
  rw [p.hole k] at W
  exact Nat.not_le_of_lt W (m.2.2.2 _ (((p.track k).key.mem W).mp K) (by omega))

end BLBMS.Ordinary
