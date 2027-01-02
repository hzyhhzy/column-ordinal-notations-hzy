import BLBMS.AuxStep
/-! Remove the last auxiliary column without assuming completion of
any extension of the actual output. -/
namespace BLBMS.Ordinary
set_option autoImplicit false
variable {o : Ordinary} {x y z i j k n : Nat} {a b u : Graph} {F G : Nat → Nat}
  {p q : Frame}

namespace Base
variable (h : Base o)
include h


omit h in theorem raw_prefix (k : Nat) :
    Same (o.pending k) (o.raw (k+1)) (o.pending k).length := by
  rw [raw_succ]; exact Same.leftArg _ _

theorem foundation (k : Nat) :
    Same o.proto (o.raw (k+1)) o.proto.length :=
  h.init.trans ((raw_prefix (o:=o) k).down h.init.right)

theorem raw_build (s : Complete (o.raw (k+1)) b) (u : Healthy b) :
    ∃ G, Built (o.raw (k+1)) b o.v G := by
  rw [←h.proto_len]
  exact Built.make s u (h.raw _) (h.foundation k) h.done

theorem before_end (d : Built (o.raw (k+1)) b o.v G) :
    ∃ a F, Built (o.pending k) a o.v F ∧ Earlier a b F G (o.pending k).length := by
  have U : Opening (o.raw (k+1)) (o.target k) (o.pending k).length := by
    rw [h.hole]; exact (h.unroll k).target
  exact d.before (raw_prefix (o:=o) k).symm (h.keeps k).right
    (h.safe_prefix (raw_prefix (o:=o) k) U d.trace.source.toForm)

theorem gate :
    ∃ y, o.front.Live (.slot y) ∧ (o.front.trim (.slot y)).a=o.raw 0 ∧
      (o.front.trim (.slot y)).On o.r ∧
      (o.q=past (o.raw 0) o.r → (o.front.trim (.slot y)).Closed o.r) := by
  have s := h.old_ok
  obtain ⟨y,J⟩ := s.gate (Nat.lt_of_le_of_lt (Nat.zero_le _) h.rt)
  have U := J.active s
  have E : (o.front.trim (.slot y)).a=o.raw 0 := by
    rw [J.remove s,raw_zero]
    change (o.a.take o.v).take o.t=o.a.take o.t
    rw [List.take_take,Nat.min_eq_left (Nat.le_of_lt h.tv)]
  have H : o.front.Live (.start o.r) := h.on
  refine ⟨y,U,E,U.downward s H (J.all s H h.rt),?_⟩
  intro eq
  rcases h.cases_q with ⟨_,p,_⟩|⟨_,_,k,f⟩
  · have C := h.on.shut s (h.closing p)
    have D := (h.on.col s).site_eq
    have P := U.downward s C (J.all s C (show site o.proto o.r < o.t from D.symm ▸ h.rt))
    exact P.2.1 ((U.restrict s).same.key.col
      (by rw [E,h.raw0];exact h.rt) (h.on.col s)).kind
  have K := (h.short_proto.key.mem (by rw [h.raw0];exact f)).mp k
  exact (Nat.ne_of_lt (head_mem K).2.1 eq).elim

theorem end_feed {c : Bool} (_d : Built (o.raw (k+1)) b o.v G)
    (v : Built (o.pending k) a o.v F) (e : Earlier a b F G (o.pending k).length) :
    Feed (o.aux k a F) ⟨b,x,c⟩ (G (o.target k)) (fence G (o.q+(k+1)*o.width)) false :=
  ⟨h.warm v,e.same,e.agree (h.pending k).col.bound,rfl,
    e.size.trans (congrArg (fence G) (h.hole k))⟩

theorem end_trial (d : Built (o.raw (k+1)) b o.v G)
    (v : Built (o.pending k) a o.v F) (e : Earlier a b F G (o.pending k).length) :
    ∃ y, ∃ q : Frame, o.front.Live (.slot y) ∧ q.a=b ∧
      Weld (o.front.trim (.slot y)) (o.aux k a F) q o.pivot o.r o.q
        (G (o.target k)) (fence G (o.q+(k+1)*o.width))
        (Shown (o.raw 0) o.q) (Traced (o.raw (k+1)) (o.q+(k+1)*o.width) G)
        (G ∘ o.shift (k+1)) false := by
  obtain ⟨y,h',EQ,D,V⟩ := h.gate
  have M : Overlay (o.raw 0) (o.raw (k+1)) b o.r o.q (o.target k) ((k+1)*o.width)
      ((k+1)*o.dropDepth) (o.shift (k+1)) G :=
    ⟨h.unroll _,d.trace,d.toFreeze.down (Nat.le_of_lt h.qv)⟩
  have J := (h.observe v).extend e.same v.trace.result.toForm d.trace.result.toForm
  rw [e.agree (h.pending k).col.bound,e.size,h.hole] at J
  have W := M.across.screen_of d.trace.result J
  have P := h'.project h.old_ok
  refine ⟨y,⟨b,G (o.shift (k+1) (o.front.trim (.slot y)).tip),(o.front.trim (.slot y)).shut⟩,h',rfl,?_⟩
  generalize o.front.trim (.slot y)=p at P D V EQ ⊢
  obtain ⟨a',x,c⟩ := p
  change a'=o.raw 0 at EQ
  subst a'
  refine ⟨M.install P D d.done V W,?_,h.end_feed d v e⟩
  apply h.cut_at.restrict h.short_proto (by rw [h.raw0];exact h.qt)
  intro f
  rw [h.raw0]
  rcases h.cases_q with ⟨_,g,_⟩|⟨_,_,_,g⟩
  · omega
  exact g

#print axioms Base.end_trial
end Base

end BLBMS.Ordinary
