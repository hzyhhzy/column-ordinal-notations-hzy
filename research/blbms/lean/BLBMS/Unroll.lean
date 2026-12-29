import BLBMS.Loop

namespace BLBMS.Ordinary
set_option autoImplicit false

variable {o : Ordinary} {k x y z j : Nat}

theorem Pending.joint (p : Pending o k) (g : x < o.q+(k+1)*o.width)
    (m : NextHead (o.pending (k+1)) (o.target k) x (o.q+(k+1)*o.width)) :
    Seam (o.pending (k+1)) x (o.q+(k+1)*o.width) := by
  obtain ⟨w,h,rfl⟩ := p.adj g m
  have a := p.toReady
  have n := a.prefix
  have v : o.q < o.v := Nat.lt_of_le_of_lt a.qt a.tv
  have k' := (n.key.mem v (t:=o.r)).mpr
    ((p.mount.root_heads (Nat.le_refl o.q) (by rw [a.proto_len];exact v)).mp m.2.1)
  have G : dest o.a o.v = o.q := by
    rcases a.alts with ⟨_,u,_⟩|⟨_,u,_⟩
    · exact (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (head_mem k').2.1 (Nat.le_of_eq u.symm))).elim
    exact u.symm
  have D : dest o.a o.v ∈ heads o.a (parent o.a o.v) := by rw [G,a.par]; exact k'
  have F := a.form.shared a.tcol h D
  rw [G] at F
  have J := a.rcol.head k'
  have Y := n.key.head v J
  have P := J.parent_lt a.form.scope
  have A := (a.form.link J).pastTarget
  obtain ⟨z,b,U,W,Z⟩ := F.bounded a.form.toForm J
  rw [owner_equal k'] at P A W
  have R := (a.track k).ray p.coherent.toForm (p.early h.1 h.2.2.1 P W U) g
  have V := p.carried (Nat.le_refl _) Y
  unfold Seam
  rw [p.trans.parent (Nat.le_refl _) Y V.addr,V.fixed,
    ← n.key.root v,← n.dest v,shift_early _ _ P,shift_early _ _ A]
  exact ⟨_,_,R,Z⟩

theorem Pending.paste (p : Pending o k) :
    Paste o.proto (o.pending (k+1)) o.r o.q (o.target k) ((k+1)*o.width)
      ((k+1)*o.dropDepth) (o.shift (k+1)) := by
  refine ⟨p.trans,p.done.toCoherent,by rw [p.base]; exact p.coherent,
    ?_,fun _ i v => .inl (p.carried i v),fun _ i m => p.joint i m⟩
  intro x l m
  have k' := m.bound
  rw [p.proto_len] at k'
  rw [p.next_cell _ l k',p.prefix.eq k',move,carry,if_neg (Nat.succ_ne_zero _),m.kind]
  rfl

theorem Pending.go (p : Pending o k) : Pending o (k+1) := by
  have h := p.toReady
  have a := p.paste
  have E := h.prefix
  have T := E.key.col h.tv h.tcol
  have r := Nat.lt_trans h.rt h.tv
  have q := h.qt
  have b := a.col q T
  refine ⟨h,a.result,b,?_,?_,?_,?_,?_,?_⟩
  · rw [target,a.toMount.past q T.bound,a.len]
    exact congrArg (·+_) (past_take o.a o.v o.t (Nat.le_of_lt (head_mem h.hmem).2.1))
  · have V := (h.track k).key.vis
      (Nat.lt_of_lt_of_le p.col.bound (Nat.le_of_eq (h.hole k)))
    exact visible_trans (show o.r ∈ BLBMS.visible (o.pending (k+1)) (o.target k)
      by rw [← V]; exact p.visible)
      (a.target.visible (Nat.add_le_add_right q _) b.bound)
  · rw [target,a.toMount.height q T.bound p.raised,height,← E.key.vis h.tv]
    rfl
  · intro x u v
    have f := Nat.le_trans q (Nat.le_of_lt u)
    have L : x < o.proto.length := by rw [h.proto_len]; exact v
    rw [target,a.heads q f T.bound L,← E.key.mem v]
  · intro x z y v w
    have I := Nat.le_trans q (Nat.le_of_lt (head_mem y).1)
    have H := E.ray h.form.toForm w v
    have J := a.ray (.inr (.inr (.inr I))) H
    have O := w.finish.mem (w.finish.lt_end (w.targetHead h.form.toForm (h.tcol.head y))).1
    have A := h.root_lt y v w
    have k' := (E.key.mem (Nat.lt_trans A (Nat.lt_of_le_of_lt h.qt h.tv))).mp O
    rw [a.lateEq I,a.start] at J
    exact J.thenRay (a.partners k' A).2.2
  intro x u z w y v R Z Q
  have I := Nat.le_trans q (Nat.le_of_lt (head_mem y).1)
  have J := a.ray (.inr (.inr (.inr I))) (E.ray h.form.toForm Q v)
  rwa [a.lateEq I,a.early R,a.early Z] at J

theorem Ready.pending (h : Ready o) (n : Nat) : Pending o n := by
  induction n with
  | zero => exact h.begin
  | succ n ih => exact ih.go

theorem Ready.raw (h : Ready o) (n : Nat) : Coherent (o.raw n) := by
  rw [← h.raw_take n]
  exact (Clip.take _ _).coherent (h.pending n).coherent

end BLBMS.Ordinary

namespace BLBMS
set_option autoImplicit false

theorem Finished.raw {a : Graph} (s : Finished a) (e : Exposed a) (n : Nat) :
    Coherent (rawFS a n) := by
  dsimp only [rawFS]
  split
  · exact (Clip.take _ _).coherent s.toCoherent
  rename_i h
  split
  · exact (special_ready s e (by simpa using h) (by assumption)).raw n
  exact (ordinary_ready s (Bool.eq_false_iff.mpr (by assumption))).raw n

theorem Finished.rawFS {a : Graph} (s : Finished a) (n : Nat) :
    Coherent (BLBMS.rawFS (BLBMS.normalize a) n) :=
  s.active.raw s.exposed n

end BLBMS
