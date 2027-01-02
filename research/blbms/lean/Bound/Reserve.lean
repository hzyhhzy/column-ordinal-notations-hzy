import Bound.WeightRay
/-! Missing root heads in a block have strictly smaller weights. -/
namespace BLBMS
open Ordinal
noncomputable section
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y u n m : ℕ} {d : Bool}
variable {α β γ : Ordinal.{0}}

/-- At the outermost level the global ceiling suffices. In a recursive
call each missing root head is in the frozen part of the graph. -/
structure Reserve (a : Graph) (n : ℕ) (α : Ordinal.{0}) : Prop extends Coherent a where
  colors : Palette a n
  safe : ∀ ⦃x y⦄, Missing a x y →
    weight a n (parent a x) (y+1) < α ∧
    (α = ceiling n ∨ ∀ ⦃j⦄, Need a j → y < j)

theorem Coherent.reserve (s : Coherent a) : Reserve a a.length (ceiling a.length) :=
  ⟨s,s.palette,fun _ _ _ => ⟨weight_lt _ _ _ _,.inl rfl⟩⟩

theorem Reserve.bound (s : Reserve a n α) (p : Need a i) :
    weight (fillData a i).staged n (owner a i) (i+1) < α :=
  (p.stage_le s.colors).trans_lt (s.safe p.missing).1

theorem Reserve.stage (s : Reserve a n α) (p : Need a i) :
    Reserve (fillData a i).staged n (weight (fillData a i).staged n (owner a i) (i+1)) := by
  refine ⟨p.stage_coherent,p.stage_palette s.colors,?_⟩
  intro x y h
  obtain ⟨b,l⟩ := p.stage_missing h
  rw [←owner_equal h.mem,owner_equal b]
  exact ⟨weight_strict p.stage_mem n l,.inr (fun _ k =>
    l.trans (k.missing.pending p.stage_coherent.toForm p.stage_processed))⟩

theorem Reserve.output (s : Reserve a n α) (p : Need a i) :
    Reserve (fillData a i).output n α := by
  refine ⟨p.output,p.output_palette s.colors,?_⟩
  intro x y h
  have v := p.width_pos
  rcases p.output_missing h with ⟨b,l⟩|⟨j,k,u,rfl⟩
  · rw [←owner_equal h.mem,owner_equal b,
      p.retains.weight_eq p.stage_coherent.toForm p.output.toForm n _ (by omega : y+1 ≤ i+(fillData a i).width)]
    exact ⟨(weight_mono _ _ _ (Nat.succ_le_succ l)).trans_lt (s.bound p),
      .inr (fun _ q => l.trans_lt (p.after q))⟩
  obtain ⟨B,W⟩ := s.safe u
  rcases W with e|w
  · exact ⟨by rw [e]; exact weight_lt _ _ _ _,.inl e⟩
  have M := w p
  rw [←owner_equal h.mem,leap_lower M,←p.unchanged.key.own M,owner_equal u.mem,
    p.unchanged.weight_eq p.toForm p.output.toForm n _ M]
  exact ⟨B,.inr (fun _ q => M.trans (p.after q))⟩

theorem Reserve.inserts (s : Reserve a n α) (p : Inserts a b) : Reserve b n α := by
  induction p with
  | refl => exact s
  | step q _ ih => exact ih (s.output q)

#print axioms Reserve.stage
#print axioms Reserve.output
end
end BLBMS
