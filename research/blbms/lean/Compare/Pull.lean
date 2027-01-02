import Compare.Replaced
/-! Replace a chosen head with its old target, leaving the earlier branch in place. The old head need not be marked. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


structure Pull (a b : Graph) (o : Ordinary) (f : Nat → Nat) : Prop
    extends Ordinary.Leading o b f where
  old : Holder a
  lower : Smaller a b
  was : IsHead a o.v
  clip : Clip a o.a

theorem Holder.pull (A : Holder a) (N : AllNext) (E : IsHead a i)
    (q : IsHead a (dest a i)) : ∃ b o f, i=o.v ∧ Pull a b o f := by
  let x := trimAt a (i+1)
  have L : x.length=i+1 := trimAt_size _ E.bound
  have l : x.length - 1=i := by omega
  have h : i<x.length := by omega
  have P : Clip a x := trimAt_clip _ _
  have u := P.head h E
  have S : Holder x := A.trim E.bound
  let o := ordinaryData x
  have w : i=o.v := l.symm
  have T : o.Base :=
    ⟨ordinary_ready S.ok.2 (by rw [l]; exact u.kind),norm_exposed _,S.ok.1⟩
  obtain ⟨b,f,m,d⟩ := T.auxiliary S rfl N 1
  have v : o.q∈heads o.a o.r := by
    rcases T.alts with ⟨e,_⟩|⟨_,_,e,_⟩
    · have r := T.rcol
      rw [←e,←w] at r
      have M : IsHead x (dest x i) := (P.goal h) ▸ P.head
        (Nat.lt_trans (A.ok.1.dest_lt E) h) q
      have k := r.kind
      change (cell x (dest x i)).column=true at k
      rw [M.kind] at k;contradiction
    exact e
  refine ⟨_,o,_,w,⟨⟨T,d,v⟩,A,A.before E.bound m,?_,P⟩⟩
  rwa [←w]

namespace Pull
variable {o : Ordinary} (T : Pull a b o f)
include T

theorem pos : o.v<o.a.length := T.last.bound

theorem root : parent a o.v=o.r := (T.clip.root T.pos).trans T.par

theorem slot : owner a o.v=o.t := (T.clip.own T.pos).trans T.own

theorem aim : dest a o.v=o.q := by
  rw [T.clip.goal T.pos]
  rcases T.alts with ⟨_,e,_⟩|⟨_,e,_⟩
  · have m := (head_within T.hit).2
    omega
  exact e.symm

theorem donor : o.q∈heads a o.r := (T.clip.mem (Nat.lt_trans T.qv T.pos)).mpr T.hit

theorem top : IsCol a o.t := T.slot ▸ T.was.ownerCol T.old.ok.1.scope

theorem parentCol : IsCol a o.r := T.root ▸ T.was.parentCol T.old.ok.1.scope

theorem target : IsHead a o.q := T.parentCol.head T.donor

theorem change : Replaced a b o.a o.v :=
  ⟨T.old.ok,T.lower.ok,T.was,by rw [T.slot];exact T.included,T.clip,T.len,T.kept⟩

theorem parent_eq : parent b o.v=parent a o.q := T.edges.1.trans (T.clip.root (Nat.lt_trans T.qv T.pos)).symm

theorem dest_eq : dest b o.v=dest a o.q := T.edges.2.1.trans (T.clip.goal (Nat.lt_trans T.qv T.pos)).symm

theorem sameStar (s : past a o.q≤o.v) : marked a o.q → marked b o.v :=
  fun m => T.flag.mpr (T.clip.back (Nat.lt_trans T.qv T.pos) (Nat.lt_of_le_of_lt s T.pos) m)

end Pull

end BLBMS
