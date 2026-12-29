import BLBMS.ForwardRay
/-! The active part of a supplied prefix and its overlap with the tail. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

variable {s p' q' : Frame} {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}
    {c : Bool}
namespace Weld
variable (A : Weld p s q i r l t m K L F c)
include A


theorem length_lo : m≤s.a.length := by rw [A.feed.length]; unfold fed; split <;> omega
theorem length_hi : s.a.length≤m+1 := by rw [A.feed.length]; unfold fed; split <;> omega

theorem front_row (h : q.Live e) (k : e.atV < m) : e.base q.a ≤ t := by
  rcases A.far with z|z
  · exact Nat.le_trans h.row.le (Nat.le_of_eq z)
  have d := A.dst.lo z
  have b := Nat.lt_of_le_of_lt (Event.base_le q.a e) k
  exact A.right.old_col d (A.dst.bound z) (h.row.resolve_right (by omega)) b

theorem reads (h : q.Live e) (k : e.atV<m) (v : e ≠ .slot t) : s.Live e := by
  have b := A.front_row h k
  have f := A.supply
  have l := Nat.lt_of_lt_of_le k A.length_lo
  rw [←A.feed.apex] at b
  have n := f.prev h.row b
  cases e with
  | start => exact n
  | slot x =>
    refine ⟨f.same.key.site_eq l ▸ n,fun u => ?_,l⟩
    have g := (f.same.key.kind l).trans u
    have a := (show IsCol q.a x from ⟨h.2.2,g⟩).site_eq
    change site q.a x ≤ _ at b
    rw [a] at b
    exact f.back (a ▸ h.1) (Nat.lt_of_le_of_ne b
      (fun c => v (congrArg _ (c.trans A.feed.apex)))) (h.2.1 g)

theorem absent : ¬s.Live (.slot t) := by
  intro g
  have k := g.2.1 (A.feed.apex ▸ A.feed.valid.column.kind)
  have l : t < past s.a t := by rw [←A.feed.apex]; exact past_gt A.feed.valid.column.bound
  rcases k with u|u
  · have := A.feed.apex; omega
  exact Bool.noConfusion (u.2.symm.trans A.feed.openEnd)

theorem fed_small (h : s.Live e) :
    e.atV<m ∨ c=true ∧ e=.slot m := by
  have v := h.bound A.feed.valid
  by_cases k : e.atV < m
  · exact .inl k
  have w := A.feed.length
  have x : c=true := by cases c <;> simp [fed] at w ⊢ <;> omega
  have d : e.atV=m := by have := A.length_hi; omega
  refine .inr ⟨x,?_⟩
  cases e with
  | start y =>
    change y=m at d
    exact ((A.post_bare x).2.1.not_col (d ▸ h.col A.feed.valid)).elim
  | slot => exact congrArg _ d

theorem fed_kept (h : s.Live e) : e.atV < m ∨ L e.atV := by
  rcases A.fed_small h with k|⟨k,rfl⟩
  · exact .inl k
  obtain ⟨_,_,_,_,v,d,_⟩ := A.post k
  exact .inr (show L m from d ▸ A.image v)

theorem partition (h : q.Live e) (k : e.atV < m ∨ L e.atV) :
    s.Live e ∨ TailEvent t L e := by
  rcases k with u|u
  · by_cases e' : e=.slot t
    · exact .inr (.inl e')
    exact .inl (A.reads h u e')
  exact .inr (.inr u)

theorem exclusive (h : s.Live e) (k : TailEvent t L e) : c=true ∧ e=.slot m := by
  rcases k with rfl|k
  · exact (A.absent h).elim
  exact (A.fed_small h).resolve_left (Nat.not_lt_of_ge (A.dst.lo k))

end Weld

#print axioms Weld.partition
#print axioms Weld.exclusive
end BLBMS
