import Bound.Reserve
import BLBMS.Advance
/-! Every coherent graph completes, without an a priori fuel bound. -/
namespace BLBMS
open Ordinal
noncomputable section
set_option autoImplicit false

variable {a b : Graph} {r t i j k x y u n m : ℕ} {d : Bool}
variable {α β γ : Ordinal.{0}}

theorem Reserve.total (s : Reserve a n α) : ∃ b, Complete a b := by
  induction α using WellFoundedLT.induction generalizing a with
  | _ α lower =>
    have fill : ∀ l w : ℕ, ∀ {a : Graph} {i : ℕ}, Reserve a n α → Need a i →
        a.length-i = l → owner a i - scan a i = w → ∃ b, Complete a b := by
      intro l
      induction l using Nat.strongRecOn with
      | ind l earlier =>
        intro w
        induction w using Nat.strongRecOn with
        | ind w cursor =>
          intro g i r p L W
          obtain ⟨c,Q⟩ := lower _ (r.bound p) (r.stage p)
          obtain ⟨b,M,h⟩ := p.advance Q
          have R := r.inserts M
          cases E : mismatch b with
          | none => exact ⟨b,M.prepend (.of_done (no_mismatch.mpr E))⟩
          | some j =>
            have q := R.need E
            have Z : ∃ v, Complete b v := by
              rcases h q with e|⟨f,u⟩
              · exact earlier _ (e.trans_eq L) _ R q rfl rfl
              exact cursor _ (u.trans_eq W) R q (f.trans L) rfl
            obtain ⟨v,F⟩ := Z
            exact ⟨v,M.prepend F⟩
    cases E : mismatch a with
    | none => exact ⟨a,.of_done (no_mismatch.mpr E)⟩
    | some i => exact fill _ _ s (s.need E) rfl rfl

theorem Coherent.total (s : Coherent a) : ∃! b, Complete a b := by
  obtain ⟨b,h⟩ := s.reserve.total
  exact ⟨b,h,fun _ g => g.unique h⟩

/-- Every expansion of a nonempty standard graph has one completed result. -/
theorem Standard.total (p : Standard a) (h : a ≠ []) (n : ℕ) : ∃! b, Next a n b := by
  obtain ⟨v,s,rfl⟩ := p.original
  obtain ⟨b,q,_⟩ := (s.rawFS n).total
  have e : Next (canon v) n (canon b) := by
    refine ⟨⟨h,p.finished.readable n⟩,b,?_,rfl⟩
    rw [normalize_canon]; exact q
  exact ⟨_,e,fun _ u => u.unique e⟩

theorem Standard.eval (p : Standard a) (h : a ≠ []) (n : ℕ) :
    ∃ fuel b, evalFS fuel a n = some b ∧ Standard b := by
  obtain ⟨b,q,_⟩ := p.total h n
  obtain ⟨f,w⟩ := (Next.iff_eval.mp q).2
  obtain ⟨m,t⟩ := p
  exact ⟨f,b,w,m,t.next ⟨n,q⟩⟩

#print axioms Coherent.total
#print axioms Standard.total
#print axioms Standard.eval
end
end BLBMS
