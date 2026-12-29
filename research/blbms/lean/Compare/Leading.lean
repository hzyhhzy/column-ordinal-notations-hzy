import Compare.AuxRead
/-! The leading copy in a complete auxiliary block has no extra stars before it. Its parent, target and star are the old donor’s. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


theorem Spread.reduction (D : Spread a b f) (e : IsHead a h) :
    Iso a h b (f h) (IsMap f) := by
  induction D generalizing h with
  | base _ => exact Iso.refl e
  | add v P ih =>
    exact (((v.skeleton e).simple.trans (ih (v.ishead e)) v.target.toForm).imp
      fun _ _ ⟨z,u,m⟩ => (congrArg _ u).trans m)

namespace Ordinary

structure Leading (o : Ordinary) (b : Graph) (f : Nat → Nat) : Prop extends Base o where
  made : Built (o.pending 1) b o.v f
  hit : o.q ∈ heads o.a o.r

namespace Leading
variable {o : Ordinary} (D : Leading o b f)
include D

theorem kept : Same o.a b o.v := (D.keeps 1).trans D.made.same

theorem readyHit : o.q∈heads o.proto o.r := (D.prefix.key.mem D.qv).mp D.hit

theorem first : o.q+(0+1)*o.width=o.v := by
  have u := D.hole 0;rw [D.len_pending] at u;simpa using u.symm

theorem fixed : f (o.q+(0+1)*o.width)=o.v := by
  have v := (D.built 0 D.made).no_gap D.done (head_within D.readyHit).2
  rw [←v,D.first,D.made.fence_eq]

theorem edges :
    parent b o.v=parent o.a o.q ∧ dest b o.v=dest o.a o.q ∧ owner b o.v=o.t := by
  have v := (D.built 0 D.made).first_edge D.readyHit
  rw [D.fixed,←D.prefix.key.root D.qv,←D.prefix.dest D.qv,show o.target 0=o.t by simp [target],
    D.made.fixed D.tv] at v
  exact v

theorem included : o.v∈heads b o.t := by
  have M := D.built 0 D.made
  have P := (M.root_heads (Nat.le_refl _) (head_within D.readyHit).bound).mpr D.readyHit
  have J := (D.made.trace.mem (head_within P).bound M.target.col.bound).mpr P
  rw [D.fixed,show o.target 0=o.t by simp [target],D.made.fixed D.tv] at J
  exact J

theorem flag : marked b o.v ↔ marked o.a o.q := by
  have M := D.built 0 D.made
  have v := (head_within D.readyHit).bound
  have z := D.made.trace.mark (M.head (Nat.le_refl _) (D.start.col.head D.readyHit)).bound
  rw [D.fixed,M.mark (Nat.le_refl _) v,←D.prefix.mark D.qv] at z
  exact z

theorem reduction : Iso o.proto o.q b o.v (IsMap (f ∘ o.shift 1)) := by
  have E := D.start.col.head D.readyHit
  have q := (D.begin.paste.whole (Nat.le_refl _) E).skeleton.simple
  have w := D.made.trace.reduction (D.begin.paste.head (Nat.le_refl _) E)
  rw [D.shift_late 0 (Nat.le_refl _)] at q
  rw [D.fixed] at w
  apply (q.trans w D.begin.paste.result.toForm).imp
  exact fun _ _ ⟨z,u,m⟩ => (congrArg f u).trans m

end Leading
end Ordinary

end BLBMS
