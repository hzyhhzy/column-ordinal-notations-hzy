import Extend

namespace WBM.Control

theorem good_of_smaller (a : Word) (α : Env) (ok : Valid a α)
    (ih : ∀ c, Lower c a → ∀ β, Valid c β → Sound c β) :
    Acc Child a := by
  constructor
  intro w child
  cases child with
  | @grow _ _ c low rows =>
    have all : (∃ β, Valid w β) ∧ Lower w a := by
      induction rows with
      | start =>
        exact ⟨⟨α,ok.clip c⟩,by unfold Lower; rw [clip_h low]; exact low⟩
      | @next b w m _ add lower diag jh =>
        obtain ⟨⟨β,v⟩,lt⟩ := jh
        exact ⟨⟨_,v.grow (ih _ lt _ v) add diag⟩,lower⟩
    obtain ⟨⟨β,v⟩,lt⟩ := all
    exact (ih _ lt _ v).good
  | @back _ b _ c m n z low higher link add rev same =>
    obtain ⟨β,g,fit⟩ := ok.link link
    have cl : Lower (clip a c) a := by unfold Lower; rw [clip_h low]; exact low
    have hi : Lower (clip a c) b := by unfold Lower; rw [clip_h low]; exact higher
    exact reverse_good g fit (ih _ cl _ (ok.clip c)) hi add rev same

/-- The order of the three conclusions matters: first accessibility of
    all valid states at height h, then Gamma, then intrinsic tokens. -/
theorem sound (a : Word) (α : Env) (ok : Valid a α) : Sound a α := by
  revert α
  induction a using lowerWF.induction with
  | h a ih =>
    intro α ok
    have g : Gamma a α := by
      apply (gamma_iff a α).mpr
      intro c w m β ξ low add same eq bd gc tr fit
      have v := ok.add add eq ⟨bd,ξ,gc,tr,fit⟩ (by intro f; cases f)
      apply good_of_smaller w β v
      intro b h
      exact ih b (by unfold Lower at *; rw [same] at h; exact h)
    exact ⟨good_of_smaller a α ok ih,g,ok.truth g⟩

def zeroEnv : Env
  | 0, _ => ()
  | _+1, _ => fun _ _ _ => False

theorem empty_valid : Valid [] zeroEnv := by
  constructor
  · intro _ _ h; cases h
  · intro _ _ h; cases h

def Rooted (b : Word) := ∃ β, Valid b β

theorem Rooted.empty : Rooted [] := ⟨_,empty_valid⟩

theorem Rooted.next {b w : Word} {m} (r : Rooted b)
    (add : Add b b w m true) (diag : Diagonal b m) : Rooted w := by
  obtain ⟨β,v⟩ := r
  exact ⟨_,v.grow (sound b β v) add diag⟩

theorem Rooted.good {w : Word} (r : Rooted w) : Acc Child w := by
  obtain ⟨α,v⟩ := r
  exact (sound w α v).good

end WBM.Control
