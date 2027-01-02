import BLBMS.WidenCut
/-! The right boundary is just after the final original vertex. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}


def fence (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => F n+1

theorem fence_id (n : Nat) : fence id n=n := by cases n <;> rfl

theorem fence_comp (F G : Nat → Nat) (n : Nat) :
    fence (F ∘ G) n=fence F (fence G n) := by cases n <;> rfl

theorem fence_leap (i w n : Nat) :
    fence (leap i w) n=if n ≤ i then n else n+w := by
  cases n with
  | zero => simp [fence]
  | succ n => rw [fence]; unfold leap; split <;> split <;> omega

theorem graph_eq (p : Same a b a.length) (q : a.length=b.length) : a=b := by
  have h := p.take
  rw [List.take_length,q,List.take_length] at h
  exact h

namespace Spread
variable (p : Spread a b F)
include p

theorem at_end : fence F a.length=b.length := by
  induction p with
  | base => exact fence_id _
  | add v _ ih =>
    rw [fence_comp,fence_leap,if_neg (Nat.not_le_of_lt v.head.bound),←v.len,ih]

theorem locations (x n : Nat) : F x<fence F n ↔ x<n := by
  cases n with
  | zero => simp [fence]
  | succ n => simp only [fence,Nat.lt_succ_iff,p.le]

theorem between (n : Nat) : n≤fence F n ∧ fence F n ≤ F n := by
  cases n with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | succ n => exact ⟨Nat.succ_le_succ (p.up _),p.lt.mpr (Nat.lt_succ_self _)⟩

theorem monotone (h : x≤y) : fence F x≤fence F y := by
  rcases Nat.eq_or_lt_of_le h with rfl|h
  · exact Nat.le_refl _
  exact Nat.le_trans (p.between _).2 (Nat.le_of_lt ((p.locations _ _).mpr h))

theorem shorter (h : n≤a.length) : fence F n≤b.length :=
  p.at_end ▸ p.monotone h

theorem slice (s : Same a a' a'.length) (d : Same b b' b'.length)
    (k : b'.length=fence F a'.length) :
    ∃ G, Spread a' b' G ∧ ∀ ⦃x⦄, x<a'.length → G x=F x := by
  induction p generalizing a' b' with
  | base q =>
    rw [fence_id] at k
    have v : a'=b' := graph_eq (s.symm.trans (d.down (Nat.le_of_eq k.symm))) k.symm
    subst b'
    exact ⟨id,.base (s.clip.coherent q),fun _ _ => rfl⟩
  | @add a b u i w G v t ih =>
    rw [fence_comp,fence_leap] at k
    split at k
    · rename_i e
      have U := (v.fixed.down e).symm.trans s
      obtain ⟨g,q,f⟩ := ih U d k
      exact ⟨g,q,fun x j => by rw [Function.comp_apply,leap_lower (Nat.lt_of_lt_of_le j e),f j]⟩
    rename_i e
    have H : a'.length+w ≤ u.length := by rw [v.len]; exact Nat.add_le_add_right s.left _
    have J : (u.take (a'.length+w)).length=a'.length+w := by simp [Nat.min_eq_left H]
    have R := Same.cut u (a'.length+w)
    obtain ⟨g,q,f⟩ := ih R d (by rw [J,k])
    refine ⟨_,.add (v.slice s R (by omega) J) q,?_⟩
    intro x j
    exact f (by rw [J]; unfold leap; split <;> omega)

end Spread
end BLBMS
