import BLBMS.Watch
/-! A ray reaching a fixed earlier column from a fresh copy has to
cross the preceding auxiliary column before its seam. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}


def Stops (a : Graph) (r l j : Nat) (c : Bool) :=
  l=past a r ∨ (j≤l ∧ j≠r ∧ (c=true → j<l))

def Barrier (a : Graph) (r l k : Nat) :=
  ∀ ⦃x⦄, x ∈ heads a k → ∃ j c, Ray a x r j c ∧ Stops a r l j c


namespace Overlay
variable (M : Overlay a u b r l t d δ F G)
include M


theorem stop_pos (s : Finished a) (U : Slot a r j) (g : Stops a r l j c)
    (H : z ∈ heads b (G t)) (J : (z=G (F j) ∧ c=true) ∨ slotLt (G t) z (G (F j))) :
    z < fence G (l+d) := by
  rcases Nat.eq_or_lt_of_le M.source.inside with k|k
  · rw [M.ends k,←M.trace.past_eq M.target.col.bound]
    exact (head_within H).2
  obtain ⟨p,v,w⟩ := g.resolve_left (Nat.ne_of_lt k)
  have f := U.mem v
  have N := M.across
  rcases Nat.eq_or_lt_of_le p with rfl|p
  · rw [M.no_gap s k]
    have X := M.roots k
    have D := M.trace.lt.mpr (head_mem ((M.root_heads (Nat.le_refl _) U.bound).mpr X)).1
    rw [M.lateEq (Nat.le_refl _)] at J
    rcases J with ⟨_,e⟩|m
    · exact (Nat.lt_irrefl _ (w e)).elim
    exact m.2.resolve_left (Nat.ne_of_gt D)
  obtain ⟨e,b,_⟩ := N.prior f p
  have Y : G t<G (F j) := (head_mem e).1
  have B : G (F j)<fence G (l+d) := b
  rcases J with ⟨rfl,_⟩|J
  · exact B
  exact Nat.lt_trans (J.2.resolve_left (Nat.ne_of_gt Y)) B

theorem onward (P : Paste a u r l t d δ F) (s : Finished a)
    (q : Watch b r l (G t) (fence G (l+d))) (v : l≤k) (C : IsCol a k)
    (h : ClearAt a k) (j : Barrier a r l k) :
    Watch b r l (G (k+d)) b.length := by
  rintro y Z _ i e ⟨z,Y⟩
  have T := M.trace
  have f := M.col v C
  obtain ⟨x,B,w⟩ := T.behind f ((M.clear v C.bound).mpr h) Z
  have H := M.target.beginLt
  have L := (head_mem B).1
  obtain ⟨y',l',d',rfl⟩ := M.late (by omega : l+d ≤ x) (head_within B).bound
  have g := (M.heads v l' C.bound d').mp B
  obtain ⟨j,c,u,d⟩ := j g
  have A := P.ray (.late l') u
  rw [M.start,M.lateEq l'] at A
  have b := Nat.le_trans M.ahead (T.up _)
  have W := (T.mem (head_within B).bound f.bound).mpr B
  obtain ⟨x,R,N,J⟩ := T.result.front (T.col f) Z W w Y (T.ray A)
    (Nat.le_trans (Nat.le_of_lt e) b)
  have X := R.targetHead T.result.toForm ((T.col f).head Z)
  have V := R.finish.mem (R.finish.lt_end X).1
  obtain ⟨d,K,G⟩ := q V (M.stop_pos s u.finish d V J) e ⟨_,N⟩
  exact ⟨_,K,R.thenRay G⟩

end Overlay
end BLBMS
