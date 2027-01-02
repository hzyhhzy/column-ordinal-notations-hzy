import BLBMS.FillSound
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t i n : Nat}

theorem ClearPath.ancestor (q : ClearPath a t) (v : Within a r t) : ClearPath a r :=
  fun _ h => q (h.trans v)

namespace Special
variable {s : Special} (q : Ready s)
include q

theorem Ready.initial (n : Nat) : Same s.proto (s.copies (n+1)) s.proto.length := by
  induction n with
  | zero =>
    rw [q.one]
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩
  | succ n ih =>
    rw [copies_succ]
    exact ih.trans ((Same.leftArg _ _).down ih.right)

theorem Ready.cover (g : Sound s.a) : Sound s.proto :=
  g.take (q.input.path q.len).safe (Nat.le_of_lt q.last.bound)

theorem Ready.path : ClearPath s.proto s.slot := by
  have J := q.edge.attached q.form.scope
  exact (prefix_same (Nat.le_of_lt q.last.bound)).symm.clearPath
    (Nat.lt_trans J.1 q.lt) ((q.input.path q.len).ancestor (J.trans q.attached))

theorem Ready.many (g : Sound s.a) (n : Nat) : Sound (s.copies n) := by
  have U := q.cover g
  induction n with
  | zero =>
    rw [q.zero]
    exact g.take ((q.input.path q.len).ancestor q.attached).safe (Nat.le_of_lt q.edge.bound)
  | succ n ih =>
    cases n with
    | zero => rw [q.one]; exact U
    | succ n =>
      have p := q.fit n
      have V := p.source.beginLt
      have X := q.initial (n+1)
      apply p.sound U _ (p.old.clearPath V q.path)
      · intro y m u
        exact head_disjoint ((p.old.key.mem u).mp m)
          ((X.key.mem (head_within q.pre.atRoot).bound).mp q.pre.atRoot) u
      · intro x l e
        apply bump_head l e
        · rw [q.grow (n+1)]
          exact addBlock_cell (q.copy_len _) l e.bound
        exact congrArg List.length (p.old.key.vis V).symm
      rw [copies_succ s (n+1),←q.copy_len (n+1),List.take_left]
      exact ih

end Special
namespace Ordinary
variable {o : Ordinary} {k : Nat}

theorem Ready.cover (h : Ready o) (g : Sound o.a) (e : Exposed o.a) : Sound o.proto :=
  g.take (e.path h.len).safe (Nat.le_of_lt h.last.bound)

theorem Ready.clearBase (h : Ready o) (e : Exposed o.a) : ClearPath o.proto o.t :=
  h.prefix.clearPath h.tv ((e.path h.len).ancestor (head_within h.hmem))

theorem Ready.paths (h : Ready o) (e : Exposed o.a) (k : Nat) :
    ClearPath (o.pending k) (o.target k) := by
  induction k with
  | zero =>
    rw [pending_zero o (Nat.le_of_lt h.tv)]
    simpa [target,proto] using h.clearBase e
  | succ k ih =>
    have P := h.pending k
    have Q := P.paste
    have U := (h.track k).clearPath Q.target.beginLt ih
    have S := Q.target.safe Q.form U
    intro z v m
    have j := Nat.add_le_add_right h.qt ((k+1)*o.width)
    rcases Nat.lt_or_ge z (o.q+(k+1)*o.width) with l|l
    · exact Nat.not_le_of_lt v.2 (Nat.le_trans (S l m) j)
    obtain ⟨x,u,G,rfl⟩ := Q.late l (Nat.lt_trans v.1 v.bound)
    have H := Q.sourceForm.star_head G (by
      rcases vertex G with C|C
      · exact ((Q.col u C).clear Q.form m).elim
      exact (P.carried u C).star.symm.trans m)
    apply h.clearBase e _ (show marked o.proto x from (P.carried u H).star.symm.trans m)
    rw [Within,target,Q.toMount.past u G] at v
    exact ⟨by omega,by omega⟩

theorem Ready.series (h : Ready o) (g : Sound o.a) (e : Exposed o.a) (k : Nat) :
    Sound (o.pending k) := by
  have A := h.cover g e
  induction k with
  | zero =>
    rw [pending_zero o (Nat.le_of_lt h.tv)]; exact A
  | succ k ih =>
    have P := h.pending k
    have Q := P.paste
    apply Q.sound A (by rw [P.base]; exact ih)
      ((h.track k).clearPath Q.target.beginLt (h.paths e k)) _ (fun _ => P.carried)
    intro y m l
    have U := h.keeps (k+1)
    have V := Nat.lt_of_le_of_lt h.qt h.tv
    exact U.key.before (Nat.lt_trans l V) (h.opening.ends
      ((h.prefix.key.mem (Nat.lt_trans l V)).mpr m) l) V

theorem Ready.sound (h : Ready o) (g : Sound o.a) (e : Exposed o.a) (k : Nat) :
    Sound (o.raw k) := by
  rw [←h.raw_take k]
  exact (h.series g e k).take (h.paths e k).safe (Nat.le_of_lt (h.pending k).col.bound)

end Ordinary
end BLBMS
