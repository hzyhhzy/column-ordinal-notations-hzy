import BLBMS.NoLeading
/-! Turn a completed copy into a trial, with the old terminal
position carried to the new reading. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}

namespace Overlay
variable (M : Overlay a u b r l t d δ F G)
include M


theorem step (h : Shown a l x) (e : IsHead a x) :
    Stayed r l a (Shown a l) (dest a x) ∧
    (G ∘ F) (dest a x)=dest b ((G ∘ F) x) := by
  refine ⟨?_,?_⟩
  · rcases Nat.lt_or_ge (dest a x) l with v|v
    · exact .inl ⟨Port.goal M.source M.sourceForm e (.late h.1),v⟩
    exact .inr ⟨v,(M.sourceForm.link e).target.bound,h.2.2.goal M.sourceForm e⟩
  rw [Function.comp_apply,Function.comp_apply,M.lateEq h.1,M.trace.goal (M.head h.1 e),
    (M.edges h.1 e).1]

theorem stitch (s : Screen a b r l (G t) (fence G (l+d)) (G ∘ F)) :
    Stitch a b r l (G t) (fence G (l+d)) (Shown a l) (Traced u (l+d) G) (G ∘ F) false := by
  refine ⟨M.across,M.map,fun _ h => M.off h,fun _ h g _ => M.step h g,fun _ => s,
    by simp,?_,?_⟩
  · intro w
    have f := M.roots w
    exact ⟨Nat.le_refl _,(head_within f).bound,M.clearL.peer M.source.col f M.sourceForm⟩
  intro e
  rw [M.trace.past_eq M.target.col.bound,←M.ends e]

theorem tip (p : Frame.Ok ⟨a,x,c⟩) (e : Frame.On ⟨a,x,c⟩ r)
    (k : l=past a r → Frame.Closed ⟨a,x,c⟩ r) :
    x=r ∨ Shown a l x := by
  have H : IsCol a x := p.column
  have J : past a x=a.length := p.final
  have G := M.source.inside
  have D := M.source.beginLt
  have B := H.bound
  have S := M.source.stop
  rcases Nat.lt_or_ge x l with v|v
  · rcases Nat.lt_trichotomy x r with h|h|h
    · exact (Nat.not_le_of_lt h e.le).elim
    · exact .inl h
    have E := M.source.no_side H h v
    have := past_le a r
    have A := k (by omega)
    change past a r ≤ x ∨ r=x ∧ c=true at A
    omega
  exact .inr ⟨v,B,p.clear⟩

theorem install (p : Frame.Ok ⟨a,x,c⟩) (e : Frame.On ⟨a,x,c⟩ r) (j : Healthy b)
    (k : l=past a r → Frame.Closed ⟨a,x,c⟩ r)
    (s : Screen a b r l (G t) (fence G (l+d)) (G ∘ F)) :
    Thread ⟨a,x,c⟩ ⟨b,G (F x),c⟩ r l (G t) (fence G (l+d))
      (Shown a l) (Traced u (l+d) G) (G ∘ F) false := by
  have y := M.tip p e k
  have S := M.stitch s
  have v := M.target.col.bound
  refine ⟨S,p,?_,Nat.le_trans (Nat.le_add_right _ _) (M.trace.between _).1,?_,y,rfl,rfl,k,by simp⟩
  · change Frame.Ok ⟨b,(G ∘ F) x,c⟩
    have H : IsCol a x := p.column
    have B : past a x=a.length := p.final
    rcases y with rfl|y
    · rw [S.root]
      have W := (M.trace.clear v).mpr M.clearR
      exact ⟨j,M.trace.col M.target.col,S.full_shared W B,W⟩
    exact ⟨j,S.col y H,S.full y B,S.dst.clear (S.image y)⟩
  have W := M.anchor.fixed M.source.beginLt
  rcases M.view with h|h
  · exact .inl (W.symm.trans (congrArg G h))
  exact .inr (W ▸ (M.trace.vis v).mpr h)

end Overlay
end BLBMS
