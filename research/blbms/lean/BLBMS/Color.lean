import BLBMS.Frontier
/-! Count the unstarred edges on a path to a column end. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


def color (a : Graph) (x : Nat) : Nat :=
  if (cell a x).column then 0
  else if _h : dest a x < x then color a (dest a x) + (if (cell a x).star then 0 else 1)
  else 0
termination_by x

def Palette (a : Graph) (n : Nat) := ∀ ⦃x⦄, x < a.length → color a x ≤ n

theorem IsCol.color_zero (h : IsCol a x) : color a x = 0 := by rw [color,if_pos h.kind]

theorem Form.color_step (s : Form a) (h : IsHead a x) :
    color a x = color a (dest a x) + (if (cell a x).star then 0 else 1) := by
  rw [color,if_neg (by simp [h.kind]),dif_pos (s.dest_lt h)]

theorem Form.palette (s : Form a) : Palette a a.length := by
  have E : ∀ x, x < a.length → color a x ≤ x := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro k
      rcases vertex k with g|g
      · rw [g.color_zero]; omega
      have u := s.dest_lt g
      have w := ih _ u (Nat.lt_trans u k)
      rw [s.color_step g]
      split <;> omega
  exact fun x h => Nat.le_trans (E x h) (Nat.le_of_lt h)

theorem Ray.color_path (s : Form a) {d : Bool} (r' : Ray a x r y d) :
    if d then color a x = color a y else color a y < color a x := by
  induction r' with
  | stop => rfl
  | @hop x _ _ b e _ ih =>
    rw [s.color_step e]
    cases k : (cell a x).star <;> cases b <;> simp only [Bool.false_and,Bool.true_and,
      Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem Ray.same_color (s : Form a) (r' : Ray a x r y true) : color a x = color a y :=
  r'.color_path s

theorem Same.color_eq (s : Form a) (t : Form b) (w : Same a b n) (h : x < n) :
    color b x = color a x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases vertex (Nat.lt_of_lt_of_le h w.left) with k|k
    · rw [k.color_zero,(w.key.col h k).color_zero]
    rw [t.color_step (w.key.head h k),s.color_step k,←w.dest h,←w.eq h,
      ih _ (s.dest_lt k) (Nat.lt_trans (s.dest_lt k) h)]

theorem Inflate.color_eq {d : Nat} (p : Inflate a b i d) (t : Form b) (h : x < a.length) :
    color b (leap i d x) = color a x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases vertex h with k|k
    · rw [k.color_zero,(p.col k).color_zero]
    rw [t.color_step (p.ishead k),p.form.color_step k,p.goal k,p.mark k,
      ih _ (p.form.dest_lt k) (Nat.lt_trans (p.form.dest_lt k) h)]

theorem Need.stage_ray (p : Need a i) :
    Ray (fillData a i).staged i (parent a i) (scan a i) true := by
  have g := Ray.direct p.stage_coherent.toForm (p.stage_win.head (Nat.lt_succ_self _) p.head)
  rw [←p.stage_win.root (Nat.lt_succ_self _),p.stage_dest,
    show (cell (fillData a i).staged i).star = true from p.stage_star] at g
  exact g

theorem Need.output_ray (p : Need a i) :
    Ray (fillData a i).output i (parent a i) (scan a i) true :=
  p.retains.ray p.stage_coherent.toForm p.stage_ray (Nat.lt_add_of_pos_right p.width_pos)

#print axioms Ray.color_path
#print axioms Need.output_ray
#print axioms Inflate.color_eq
end BLBMS
