import Bound.Weight
/-! A ray never increases the weight when read back from its endpoint. -/
namespace BLBMS
open Ordinal
noncomputable section
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y u n m : ℕ} {d : Bool}
variable {α β γ : Ordinal.{0}}

theorem Ray.charge_lt (s : Form a) (c : Palette a n) (q : Ray a x r y false) :
    charge a n x < charge a n y := by
  have l : color a y < color a x := q.color_path s
  have w := c q.source
  apply (opow_lt_opow_iff_right one_lt_omega0).mpr
  exact Nat.cast_lt.mpr (by omega)

/-- Strengthening by the strict inequality lets us treat groups of
equal endpoints without formally partitioning the prefix into lists. -/
theorem Coherent.weight_ray (s : Coherent a) (c : Palette a n)
    (t' : IsCol a t) (v : x ∈ heads a t) (q : Ray a x r y d) (g : y ∈ heads a r) :
    weight a n t (x+1) ≤ weight a n r (y+1) ∧
    (d = false → weight a n t (x+1) < weight a n r (y+1)) := by
  induction x using Nat.strongRecOn generalizing y d with
  | ind x ih =>
    have P : ∀ k ≤ x, weight a n t k < weight a n r (y+1) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [weight,weight_step g]
        exact add_pos_of_right (charge_pos _ _ _) _
      | succ k hk =>
        intro l
        have e : k < x := l
        by_cases b : k ∈ heads a t
        · obtain ⟨u,f,h,w⟩ := s.previous q t' v b e
          rcases w.1 with E|E
          · subst u
            exact (ih k e b h g).2 (Bool.eq_false_iff.mpr (fun l => slotLt.irrefl _ _ (w.2 l)))
          have L := h.finish.before q.finish E (q.finish.col.head g)
          exact (ih k e b h (h.finish.mem E.1)).1.trans_lt (weight_strict g n L)
        rw [weight,if_neg b]
        exact hk e.le
    have f := P x le_rfl
    rw [weight_step g] at f
    rw [weight_step v,weight_step g]
    cases d with
    | false =>
      have R := weight_prior f (q.charge_lt s.toForm c)
      exact ⟨R.le,fun _ => R⟩
    | true =>
      have H : charge a n x = charge a n y := by
        rw [charge,charge,q.same_color s.toForm]
      rw [H]
      exact ⟨weight_absorb f,by simp⟩

theorem Need.stage_le (p : Need a i) (c : Palette a n) :
    weight (fillData a i).staged n (owner a i) (i+1) ≤
      weight a n (parent a i) (scan a i+1) := by
  have L := p.stage_coherent.weight_ray (p.stage_palette c) p.stage_open.col
    p.stage_mem p.stage_ray ((p.staged_same.key.mem p.lt).mp p.mem)
  rw [p.staged_same.weight_eq p.toForm p.stage_coherent.toForm n _ p.lt] at L
  exact L.1

#print axioms Coherent.weight_ray
#print axioms Need.stage_le
end
end BLBMS
