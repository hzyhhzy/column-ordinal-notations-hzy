import BLBMS.Color
/-! No insertion introduces a new color. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Need.stage_color (p : Need a i) (u : x < (fillData a i).source.length)
    (v : Port (fillData a i).source (parent a i) (scan a i) x) :
    color (fillData a i).staged ((fillData a i).shift x) = color (fillData a i).source x := by
  have S := p.source_done.toForm
  have T := p.stage_coherent.toForm
  have H := p.trans
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases v with l|l|⟨m,w⟩|l
    · rw [H.early l]
      exact H.old.color_eq S T (Nat.lt_trans l H.source.beginLt)
    · rw [l,H.start,H.target.col.color_zero,H.source.col.color_zero]
    · rw [((H.partners m w).2.2).same_color T]
      exact H.old.color_eq S T w
    rw [H.lateEq l]
    rcases Nat.eq_or_lt_of_le l with rfl|w
    · rw [p.step_eq,p.stage_ray.same_color T]
      have g := past_gt p.donor_head.bound
      rw [p.staged_same.color_eq p.toForm T p.lt,p.source_same.color_eq p.toForm S g]
    rcases vertex u with h|h
    · rw [(H.col l h).color_zero,h.color_zero]
    have q := p.body w h
    have e : Port (fillData a i).source (parent a i) (scan a i) x := .inr (.inr (.inr l))
    have f := S.dest_lt h
    rw [T.color_step (H.head l h),S.color_step h,q.star,q.fixed,
      ih _ f (Nat.lt_trans f u) (e.goal H.source S h)]

theorem Need.stage_palette (p : Need a i) (c : Palette a n) : Palette (fillData a i).staged n := by
  intro x e
  rcases Nat.lt_or_ge x i with l|l
  · rw [p.staged_same.color_eq p.toForm p.stage_coherent.toForm l]
    exact c (Nat.lt_trans l p.head.bound)
  obtain ⟨y,u,w,rfl⟩ := p.mount.late (by rw [p.step_eq]; exact l) e
  have B := w
  rw [p.source_len] at B
  rw [←p.trans.lateEq u,p.stage_color w (.inr (.inr (.inr u))),
    p.source_same.color_eq p.toForm p.source_done.toForm B]
  exact c (Nat.lt_of_lt_of_le B (past_le _ _))

theorem Need.output_palette (p : Need a i) (c : Palette a n) : Palette (fillData a i).output n := by
  intro x e
  rcases p.inflation.cases e with ⟨y,u,rfl⟩|⟨_,v⟩
  · rw [p.inflation.color_eq p.output.toForm u]
    exact c u
  rw [p.retains.color_eq p.stage_coherent.toForm p.output.toForm v]
  exact p.stage_palette c (by rw [p.staged_len]; exact v)

#print axioms Need.stage_color
#print axioms Need.output_palette
end BLBMS
