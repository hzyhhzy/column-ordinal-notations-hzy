import BLBMS.Fence
/-! Genuine completion leaves any already finished prefix unchanged. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}


structure Freeze (a b : Graph) (F : Nat → Nat) (n : Nat) : Prop where
  same : Same a b n
  fixed : ∀ ⦃x⦄, x<n → F x=x

theorem Freeze.down (f : Freeze a b F n) (h : k≤n) : Freeze a b F k :=
  ⟨f.same.down h,fun _ v => f.fixed (Nat.lt_of_lt_of_le v h)⟩

theorem Freeze.fence_eq (f : Freeze a b F n) : fence F n=n := by
  cases n with
  | zero => rfl
  | succ => rw [fence,f.fixed (Nat.lt_succ_self _)]

theorem Same.disagree (p : Same a b n) (e : i<n) : disagrees a i=disagrees b i := by
  unfold disagrees
  rw [(p.down e).take]

theorem Inserts.freeze (p : Inserts a b) (s : Coherent a)
    (g : Same u a u.length) (h : Finished u) :
    ∃ F, Spread a b F ∧ Freeze a b F u.length := by
  induction p with
  | refl =>
    exact ⟨_,.base s,⟨g.right,g.right,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | @step a i b q _ ih =>
    have E : u.length ≤ i := by
      apply Nat.le_of_not_lt
      intro v
      have D := (mismatch_none.mp (no_mismatch.mp h.done) _ v)
      rw [g.disagree v] at D
      exact D q.diff
    have X := q.unchanged.down E
    obtain ⟨G,w,m⟩ := ih q.output (g.trans X)
    refine ⟨_,.add q.widen w,X.trans m.same,?_⟩
    intro x k; rw [Function.comp_apply,leap_lower (Nat.lt_of_lt_of_le k E),m.fixed k]

theorem Complete.freeze (p : Complete a b) (s : Coherent a)
    (g : Same u a u.length) (h : Finished u) :
    ∃ F, Spread a b F ∧ Freeze a b F u.length :=
  (p.inserts s).freeze s g h

namespace Spread
variable (p : Spread a b F)
include p

theorem cover_floor (n : Nat) (k : fence F n≤y) (h : y<b.length) :
    ∃ x, n≤x ∧ x<a.length ∧ (cell a x).depth ≤ (cell b y).depth := by
  induction p generalizing n with
  | base =>
    rw [fence_id] at k
    exact ⟨_,k,h,Nat.le_refl _⟩
  | @add a b u i w G v t ih =>
    rw [fence_comp] at k
    obtain ⟨x,l,d,m⟩ := ih _ k h
    rw [fence_leap] at l
    rcases v.cases d with ⟨x,e,rfl⟩|⟨u,z⟩
    · rw [v.depth e] at m
      exact ⟨_,by unfold leap at l; split at l <;> split at l <;> omega,e,m⟩
    refine ⟨i,by split at l <;> omega,v.head.bound,?_⟩
    rcases Nat.eq_or_lt_of_le u with rfl|j
    · rwa [v.start] at m
    exact Nat.le_trans (Nat.le_of_lt (v.high j z)) m

theorem opening (o : Opening a r l) : Opening b (F r) (fence F l) := by
  have h := o.col.bound
  refine ⟨p.col o.col,(p.locations _ _).mpr o.beginLt,p.shorter o.stop,
    by rw [p.past_eq h]; exact p.monotone o.inside,?_,?_⟩
  · intro m
    have H : l<a.length := Nat.lt_of_le_of_ne o.stop fun e => by rw [e,p.at_end] at m; omega
    rw [p.fence_depth H,p.depth h]
    exact o.first H
  intro x k m
  obtain ⟨z,e,u,v⟩ := p.cover_floor _ k m
  rw [p.depth h]
  exact Nat.le_trans (o.floor e u) v

end Spread
end BLBMS
