import BLBMS.Fresh
namespace BLBMS
set_option autoImplicit false
variable {a b : Graph} {i w x n : Nat}

theorem Same.transferTwin (p : Same a b n) (s : Coherent a) (g : Coherent b)
    (v : IsHead a x) (m : marked a x) (l : past a x ≤ n) (u : past b x ≤ n)
    (t : Twin a (BLBMS.dest a x) x) : Twin b (BLBMS.dest b x) x := by
  have J := Nat.lt_of_lt_of_le (past_gt v.bound) l
  obtain ⟨H,k⟩ := s.donor v m
  rw [←p.dest J]
  exact p.twin s g H v (Nat.lt_of_le_of_lt k (Nat.lt_trans (v.attached s.scope).1 J)) l u t

namespace Need
variable (p : Need a i)
include p

theorem initialMirrors (s : Sound a) : Mirrors (fillData a i).staged i := by
  intro y h u m
  have k := Nat.lt_of_lt_of_le (past_gt h.bound) u
  have q := p.stage_win.symm.past_eq (Nat.lt_succ_of_le u)
  exact p.staged_same.mirror s p.stage_coherent (p.staged_same.symm.key.head k h)
    ((p.staged_same.mark k).mpr m) (q ▸ u) u

theorem copyMirrors (s : Sound a) (l : scan a i ≤ x)
    (h : IsHead (fillData a i).source x) (m : marked (fillData a i).source x) :
    Twin (fillData a i).source (dest (fillData a i).source x) x := by
  have k := h.bound
  rw [p.source_len] at k
  have q : past a x ≤ past a (scan a i) := by
    rcases Nat.eq_or_lt_of_le l with rfl|v
    · exact Nat.le_refl _
    exact (show Within a (scan a i) x from ⟨v,k⟩).nested
  exact p.source_same.mirror s p.source_done.toCoherent (p.source_same.symm.key.head k h)
    ((p.source_same.mark k).mpr m) q (Nat.le_trans (past_le _ _) (Nat.le_of_eq p.source_len))

theorem stageMirrors (s : Sound a) (l : i ≤ x)
    (h : IsHead (fillData a i).staged x) (m : marked (fillData a i).staged x) :
    Twin (fillData a i).staged (dest (fillData a i).staged x) x := by
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · rw [p.stage_dest]; exact p.newborn
  apply p.paste.suffixTwin (by rw [p.step_eq]; exact p.initialMirrors s) ?_
    (fun _ => p.copyMirrors s) (by rw [p.step_eq]; omega) h m
  · intro y l h e
    exact p.body (Nat.lt_of_le_of_ne l fun c => by rw [←c,p.step_eq] at e; omega) h
  intro y q k
  have R := (p.staged_same.key.mem p.lt).mp p.mem
  exact head_disjoint ((p.paste.old.key.mem k).mp q) R k

theorem outputMirrors (s : Sound a) (j : i ≤ x) (k : x < i+(fillData a i).width)
    (h : IsHead (fillData a i).output x) (m : marked (fillData a i).output x) :
    Twin (fillData a i).output (dest (fillData a i).output x) x := by
  have H := p.retains.symm.key.head k h
  have M := (p.retains.mark k).mpr m
  have V := p.widen
  apply p.retains.transferTwin p.stage_coherent p.output H M
    (Nat.le_trans (past_le _ _) (Nat.le_of_eq p.staged_len)) _ (p.stageMirrors s j H M)
  rcases Nat.eq_or_lt_of_le j with rfl|l
  · exact Nat.le_of_eq V.endgap
  exact Nat.le_trans (V.hidden l k).nested (Nat.le_of_eq V.endgap)

theorem sound (s : Sound a) : Sound (fillData a i).output := by
  have V := p.widen
  refine ⟨p.output,?_⟩
  intro y h _ m
  rcases V.cases h.bound with ⟨x,k,rfl⟩|⟨j,k⟩
  · have H : IsHead a x := ⟨k,(V.kind k).symm.trans h.kind⟩
    have M := (V.markEq k).mpr m
    rw [V.goal H]
    exact V.twin (s.donor H M).1 H (s.twin H M)
  exact p.outputMirrors s j k h m

end Need

theorem Inserts.sound (p : Inserts a b) (s : Sound a) : Sound b := by
  induction p with
  | refl => exact s
  | step h _ ih => exact ih (h.sound s)

theorem Complete.sound (p : Complete a b) (s : Sound a) : Sound b :=
  (p.inserts s.toCoherent).sound s

end BLBMS
