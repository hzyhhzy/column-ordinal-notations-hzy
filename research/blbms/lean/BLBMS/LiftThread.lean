import BLBMS.CutThread
/-! Re-entering a side block after a trial. Both readings of the
block use the very same physical graph. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


variable {p q p' q' w : Frame} {e f g : Event}

namespace Thread
variable (A : Thread p q r l t m K L F c)
include A


theorem go (u : K i) (g : IsCol p.a i) (v : past p.a i=p.a.length) (w : Bool) :
    Thread ⟨p.a,i,w⟩ ⟨q.a,F i,w⟩ r l t m K L F c := by
  refine ⟨A.toStitch,⟨A.start.valid,g,v,A.src.clear u⟩,⟨A.finish.valid,A.col u g,
    A.full u v,A.dst.clear (A.image u)⟩,A.wide,A.reaches,.inr u,rfl,rfl,?_,?_⟩
  · intro e
    exact .inl (by rw [←e]; exact A.src.lo u)
  intro _ e
  exact (Nat.ne_of_gt (Nat.lt_of_lt_of_le A.left.beginLt (A.src.lo u)) e).elim

theorem lift (h : p'.Hide p x) :
    ∃ q', q'.Hide q (F x) ∧ Thread p' q' r l t m K L F c := by
  obtain ⟨_,w⟩ := h.read
  have B := h.eq
  have X : IsHead p.a x := B.symm ▸ h.2.1
  have Z : K x := (A.tail_last w).resolve_left
    (fun g => X.not_col ((Event.slot.inj g).symm ▸ A.left.col))
  have v : Within p.a x p'.tip := B.symm ▸ h.2.2.1
  have g : IsCol p.a p'.tip := B.symm ▸ h.1.column
  have m : ClearAt p.a p'.tip := B.symm ▸ h.1.clear
  have n : past p.a p'.tip=p.a.length := by rw [B]; exact h.1.final
  have J := A.src.column (Nat.le_trans (A.src.lo Z) (Nat.le_of_lt v.1)) m g
  have G := A.go J g n p'.shut
  have N := A.head Z X
  have U := (A.within Z J).mpr v
  refine ⟨⟨q.a,F p'.tip,p'.shut⟩,⟨G.finish,N,U,?_⟩,?_⟩
  · have W : q.Last (.slot (F x)) := A.end_match w
    obtain ⟨_,sh,e⟩ := W.heads A.finish N
    have V : site q.a (F x)=q.tip := W.base A.finish
    simp only [Frame.block,e,List.take_length,V,←sh]
  rw [B] at G
  exact G

#print axioms Thread.lift

end Thread
end BLBMS
