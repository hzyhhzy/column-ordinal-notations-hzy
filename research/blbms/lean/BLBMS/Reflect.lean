import BLBMS.Joined
/-! All-star paths between retained events pull back. A path cannot
escape by going through the root of a post-substitution. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


theorem Ray.le_site (s : Form a) (u : Ray a x i y c) : i ≤ site a x := by
  rcases u.origin s with h|h
  · exact Nat.le_of_eq h.1.symm
  exact Nat.le_of_lt (visible_mem.mp h).1

theorem Ray.split_on (s : Form a) (u : Ray a x r z c) (v : Ray a x i y true)
    (e : i ≤ r) : c=true ∧ Ray a z i y true := by
  induction u with
  | stop => exact ⟨rfl,v⟩
  | @hop x r z c h w ih =>
    have A := w.le_site s
    rw [(s.link h).target.site_eq] at A
    have B := h.parent_lt s.scope
    obtain ⟨_,M,V⟩ := v.strong (by rw [h.site_eq]; omega)
    obtain ⟨rfl,D⟩ := ih V e
    exact ⟨by simp [show (cell a x).star=true from M],D⟩

namespace Stitch
variable (S : Stitch a b r l t m K L F c)
include S

theorem old_lower (u : Stayed r l a K x) (v : Stayed r l a K y) (h : F x<F y) : x<y := by
  rcases Nat.lt_trichotomy x y with q|rfl|q
  · exact q
  · omega
  have := S.strict_order v u q; omega

theorem pull {x : Nat} (u : Stayed r l a K x) (v : Stayed r l a K i) (h : IsHead a x)
    (q : Ray b (F x) (F i) y true) :
    ∃ z, Ray a x i z true ∧ Stayed r l a K z ∧ F z=y := by
  have H := S.keeps_head u h
  have A := q.le_site S.right_form
  rw [H.1.site_eq,H.2.2] at A
  rcases Nat.eq_or_lt_of_le A with E|E
  · have T := S.inject v H.2.1 E
    subst i
    have X := h.slot S.left_form.scope
    exact ⟨_,.stop X,u,(q.local_eq S.right_form (S.keeps_slot u X).2).1⟩
  have e := S.old_lower v H.2.1 E
  rcases S.head_pos u h with f|⟨j,p⟩|k
  · have J := Nat.lt_trans e (Nat.lt_trans (h.attached S.left_form.scope).1 f)
    rw [S.early f,S.early J] at q
    have t := Nat.lt_of_le_of_lt (q.index S.right_form) f
    exact ⟨_,S.saved.symm.ray S.right_form q (Nat.lt_trans f S.left.beginLt),
      S.fixed t,S.early t⟩
  · rw [owner_equal j] at e
    rw [S.early e] at q
    have T := ((S.prior j p).2.2.split_on S.right_form q (Nat.le_of_lt e)).2
    have g := S.saved.symm.ray S.right_form T p
    have d := g.marked_before S.left_form h (by rw [owner_equal j]; omega)
    rw [owner_equal j] at d
    have t := Nat.lt_of_lt_of_le (past_gt g.finish.bound) d
    exact ⟨_,g,S.fixed t,S.early t⟩
  obtain ⟨_,g,t⟩ := q.strong (by rw [H.1.site_eq,H.2.2]; omega)
  have M := (S.mark k).mpr g
  have n : ¬SpecialCut c l x := by
    rintro ⟨f,rfl⟩
    exact (S.post f).2.2.2.1 M
  obtain ⟨B,U⟩ := S.goal k h n
  rw [←U] at t
  have d := S.left_form.dest_lt h
  obtain ⟨z,D,W,Y⟩ := pull B v (S.left_form.donor h M).1 t
  exact ⟨_,Ray.hop_star h M D,W,Y⟩
termination_by x


end Stitch
end BLBMS
