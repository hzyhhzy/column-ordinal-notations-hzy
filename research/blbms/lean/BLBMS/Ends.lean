import BLBMS.Matching
/-! At a safe cut any further physical vertices force at least
one further retained vertex. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


theorem Band.exhausted (B : Band a l K) (p : l ≤ n) (q : n ≤ a.length) (g : Safe a n)
    (w : ∀ ⦃x⦄, K x → x<n) : n=a.length := by
  refine Nat.le_antisymm q (Nat.le_of_not_lt ?_)
  intro h
  have C : ClearAt a n := fun i e v => Nat.not_lt_of_ge (g e.1 v) e.2
  obtain ⟨_,_,_,x,u,_,f,_⟩ := B.missing p h C (fun e => Nat.lt_irrefl _ (w e))
  exact Nat.lt_asymm f (w u)

namespace BandMap
variable (D : BandMap a l K b m L F)
include D

theorem full (u : K x) (v : past a x=a.length) : past b (F x)=b.length := by
  refine D.dst.exhausted (Nat.le_trans (D.dst.lo (D.image u))
    (Nat.le_of_lt (past_gt (D.dst.bound (D.image u))))) (past_le _ _)
    (D.dst.clear (D.image u)).through ?_
  intro y k
  obtain ⟨z,A,rfl⟩ := D.onto k
  have T := (D.bound_iff (o:=true) u A).mp
  simp only [EdgeAt,↓reduceIte,v] at T
  exact T (D.src.bound A)

theorem final (u : K x) : past a x=a.length ↔ past b (F x)=b.length := by
  obtain ⟨G,W,e⟩ := D.back
  exact ⟨D.full u,fun h => by simpa only [e u] using W.full (D.image u) h⟩

theorem end_at (u : K x) (h : ¬marked a x) (v : x+1=a.length) : F x+1=b.length := by
  refine D.dst.exhausted (Nat.le_trans (D.dst.lo (D.image u)) (Nat.le_succ _))
    (D.dst.bound (D.image u)) ((D.dst.clear (D.image u)).after (mt (D.mark u).mpr h)) ?_
  intro y k
  obtain ⟨z,A,rfl⟩ := D.onto k
  have T := (D.bound_iff (o:=false) u A).mp
  simp only [EdgeAt,Bool.false_eq_true,↓reduceIte,v] at T
  exact T (D.src.bound A)

theorem right_end (u : K x) (h : ¬marked a x) : x+1=a.length ↔ F x+1=b.length := by
  obtain ⟨G,W,e⟩ := D.back
  exact ⟨D.end_at u h,fun k => by
    simpa only [e u] using W.end_at (D.image u) (mt (D.mark u).mpr h) k⟩

end BandMap

namespace Stitch
variable (S : Stitch a b r l t m K L F c)
include S

theorem full_shared (w : ClearAt b t) (v : past a r=a.length) : past b t=b.length := by
  refine S.dst.exhausted S.right.inside (past_le _ _) w.through ?_
  intro y g
  obtain ⟨x,k,rfl⟩ := S.onto g
  exact (S.inside k).mpr (by rw [v]; exact S.src.bound k)

theorem clear_iff (u : K x) : ¬marked a x ↔ ¬marked b (F x) := not_congr (S.mark u)

end Stitch
end BLBMS
