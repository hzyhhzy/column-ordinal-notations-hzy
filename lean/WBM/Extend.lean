import Semantics

namespace WBM.Control

def Slot := (k : Nat) → Val k
def fresh (α : Env) (p : Nat) : Slot
  | 0 => ()
  | k+1 => Private α p k

def update (α : Env) (p : Nat) (s : Slot) : Env :=
  fun k i => if i=p then s k else α k i

@[simp] theorem update_eq (α : Env) (p : Nat) (s : Slot) (k : Nat) :
    update α p s k p = s k := by simp [update]

theorem update_before {p i : Nat} (α : Env) (s : Slot) (k : Nat) (lt : i < p) :
    update α p s k i = α k i := by simp [update,Nat.ne_of_lt lt]

theorem agree_update {n p : Nat} (α : Env) (s : Slot) (lt : n < p) :
    Agree n α (update α p s) :=
  fun _ _ le => (update_before _ _ _ (Nat.lt_of_le_of_lt le lt)).symm

theorem private_congr {α β : Env} {p : Nat} (k : Nat)
    (eq : ∀ l i, i < p → α l i = β l i) :
    Private α p k = Private β p k := by
  change (fun (x : Val k) (b : Word) (u : Nat) =>
    ∃ γ : Env, Gamma b γ ∧ γ k u = x ∧ (∀ l i, i < p → γ l i = α l i)) =
    (fun (x : Val k) (b : Word) (u : Nat) =>
    ∃ γ : Env, Gamma b γ ∧ γ k u = x ∧ (∀ l i, i < p → γ l i = β l i))
  funext x b u
  apply propext
  constructor
  · rintro ⟨γ,a,h,f⟩
    exact ⟨γ,a,h,fun l i t => (f l i t).trans (eq l i t)⟩
  · rintro ⟨γ,a,h,f⟩
    exact ⟨γ,a,h,fun l i t => (f l i t).trans (eq l i t).symm⟩

theorem Valid.clip {w : Word} {α} (ok : Valid w α) (h : Height) :
    Valid (WBM.Control.clip w h) α := by
  constructor
  · intro b m e
    obtain ⟨bd,t⟩ := ok.edge (raw_clip e)
    refine ⟨?_,t⟩
    unfold Bound
    rw [clip_len]
    exact bd
  · intro k p mk
    exact ok.mark (mark_clip mk)

theorem Valid.add {b c w : Word} {β α m flag} (ok : Valid b β)
    (step : Add b c w m flag)
    (eq : Agree b.length β α)
    (added : Entry c w m α)
    (new : flag = true → ∀ k, α (k+1) w.length = Private α w.length k) :
    Valid w α := by
  constructor
  · intro t n e
    rcases step.inheritRaw e with old | ⟨rfl,rfl⟩
    · obtain ⟨bd,ξ,g,tr,fit⟩ := ok.edge old
      exact ⟨fun k i j h => Nat.le_trans (bd _ _ _ h) (Nat.le_of_lt step.longer),
        ξ,g,tr,fun k i j h => (fit _ _ _ h).trans (eq _ _ (bd _ _ _ h))⟩
    · exact added
  · intro k p mk
    rcases step.inheritMark mk with old | ⟨yes,rfl⟩
    · have le := mark_le old
      rw [← eq _ _ le,ok.mark old]
      exact private_congr k (fun l i h => eq l i (Nat.le_trans (Nat.le_of_lt h) le))
    · exact new yes k

theorem Valid.grow {b w : Word} {α m} (ok : Valid b α) (s : Sound b α)
    (step : Add b b w m true) (diag : Diagonal b m) :
    Valid w (update α w.length (fresh α w.length)) := by
  have eq := agree_update α (fresh α w.length) step.longer
  apply ok.add step eq
  · refine ⟨?_,α,s.ext,s.truth,?_⟩
    · intro k i j h
      obtain ⟨rfl,le⟩ := diag k i j h
      exact Nat.le_trans le (Nat.le_of_lt step.longer)
    · intro k i j h
      obtain ⟨rfl,le⟩ := diag k i j h
      exact eq _ _ le
  · intro _ k
    rw [update_eq]
    exact private_congr k (fun l i h => (update_before _ _ _ h).symm)

/-- This is where the high return is justified. The hypothesis is Gamma
    at the restored source, even if its height exceeds the current one.
    Its old marks need not be revalidated. -/
theorem reverse_good {w b c : Word} {β α m n z}
    (g : Gamma b β) (fit : Fits β α m) (s : Sound c α)
    (low : Lower c b) (step : Add b c w n false)
    (rev : Reverse b w m n z) (same : altitude w = altitude b) :
    Acc Child w := by
  let slot : Slot := fun k => α k z
  have eq := agree_update β slot step.longer
  apply (gamma_iff b β).mp g c w n (update β w.length slot) α low step same eq _ s.ext s.truth
  · intro k i j e
    rcases rev k i j e with ⟨h,le⟩ | ⟨rfl,rfl⟩
    · exact (fit _ _ _ h).symm.trans (eq _ _ le)
    · rw [update_eq]
  · intro k i j e
    rcases rev k i j e with ⟨_,le⟩ | ⟨_,rfl⟩
    · exact Nat.le_trans le (Nat.le_of_lt step.longer)
    · exact Nat.le_refl _

end WBM.Control
