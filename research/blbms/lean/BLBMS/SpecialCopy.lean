import BLBMS.AuxEnd
/-! The unstarred exit used for repeated blocks in the same column. -/
namespace BLBMS.Special
set_option autoImplicit false
variable {s : Special} {x y z i j k n : Nat} {a b u : Graph} {F G : Nat → Nat}
  {p q : Frame}

def parcel (s : Special) : Frame := ⟨s.proto,s.slot,false⟩
def many (s : Special) (b : Graph) : Frame := ⟨b,s.slot,false⟩

namespace Ready
variable (h : Ready s)
include h

theorem done : Finished s.proto := (Clip.take _ _).finished h.form

theorem base (v : Sound s.a) : s.parcel.Ok :=
  ⟨⟨h.cover v,h.done⟩,h.pre.column,last_right h.pre.atRoot h.pre.final,fun _ j => h.path j⟩

theorem openEnd : s.parcel.Last (.slot s.e) := .inr ⟨h.pre.atRoot,rfl,h.pre.final⟩

theorem sl : s.slot<s.e := (head_mem h.pre.atRoot).1

theorem panel (k : Nat) :
    Panel s.proto (s.copies (k+2)) s.slot s.e s.slot ((k+1)*s.width) 0
      (leap s.e ((k+1)*s.width)) := by
  have p := h.fit k
  refine p.panel (fun _ j => h.path j) (fun _ j => p.old.clearPath h.sl h.path j) ?_
  intro x l e
  apply bump_head l e
  · rw [h.grow (k+1)]
    exact addBlock_cell (h.copy_len _) l e.bound
  exact congrArg List.length (p.old.key.vis h.sl).symm

theorem full (k : Nat) : past (s.copies (k+1)) s.slot=(s.copies (k+1)).length :=
  (h.repeat k).rootEnd

theorem good (d : Built (s.copies (k+1)) b s.v G) : (s.many b).Ok := by
  have V := Nat.lt_trans h.sl h.lt
  have e := d.fixed V
  have S := (h.repeat k).initial
  have g := S.key.col h.sl h.pre.column
  have R := d.trace.terminal g.bound (h.full k)
  have T := (d.trace.clear g.bound).mpr (fun _ j => S.clearPath h.sl h.path j)
  rw [e] at R T
  exact ⟨d.done,d.same.key.col V g,R,T⟩

theorem overlay (d : Built (s.copies (k+2)) b s.v G) :
    Overlay s.proto (s.copies (k+2)) b s.slot s.e s.slot ((k+1)*s.width) 0
      (leap s.e ((k+1)*s.width)) G :=
  ⟨h.panel k,d.trace,d.toFreeze.down (Nat.le_of_lt h.lt)⟩

theorem earlier (d : Built (s.copies (k+2)) b s.v G) :
    ∃ a F, Built (s.copies (k+1)) a s.v F ∧ Earlier a b F G (s.copies (k+1)).length := by
  have V : Same (s.copies (k+1)) (s.copies (k+2)) (s.copies (k+1)).length := by
    rw [copies_succ s (k+1)]; exact Same.leftArg _ _
  have J := (h.initial k).right
  rw [h.proto_len] at J
  refine d.before V.symm J ?_
  rw [h.copy_len]
  exact (h.panel k).target.safe (h.panel k).next.toForm
    (fun _ g => (h.panel k).clearR _ g)

theorem origin (d : Built (s.copies 1) b s.v G) : s.proto=b := by
  rw [h.one] at d; exact d.full h.proto_len

theorem last_rep (d : Built (s.copies (k+2)) b s.v G) :
    let m := fence G (s.e+(k+1)*s.width)
    m ∈ heads b s.slot ∧ ¬marked b m ∧ past b m=b.length := by
  have M := h.overlay d
  have L := M.no_gap h.done (head_mem h.pre.atRoot).2.1
  have P := (M.root_heads (Nat.le_refl _) (head_within h.pre.atRoot).bound).mpr h.pre.atRoot
  have J := (d.trace.mem (head_within P).bound M.target.col.bound).mpr P
  rw [d.fixed (Nat.lt_trans h.sl h.lt)] at J
  dsimp only
  rw [L]
  refine ⟨J,?_,d.trace.terminal (head_within P).bound ?_⟩
  · rw [d.trace.mark (head_within P).bound,M.mark (Nat.le_refl _) (head_within h.pre.atRoot).bound]
    exact h.pre.clear
  rw [M.past (Nat.le_refl _) (head_within h.pre.atRoot).bound,M.len,h.pre.final]
end Ready
end BLBMS.Special
