import BLBMS.Bookmark
/-! Strict length growth on nonterminal fundamental sequences. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {c : Graph}

theorem Inserts.length_mono (p : Inserts a b) : a.length ≤ b.length := by
  induction p with
  | refl => exact Nat.le_refl _
  | step h _ ih =>
    rw [h.inflation.len] at ih
    omega

theorem Inserts.attach (p : Inserts a b) (s : Coherent c) (u : a <+: c) :
    ∃ d, Inserts c d ∧ b <+: d ∧ d.length-b.length = c.length-a.length := by
  induction p generalizing c with
  | refl => exact ⟨c,.refl _,u,rfl⟩
  | step h _ ih =>
    have k := h.follow s u
    obtain ⟨l,g⟩ := h.sync k u
    obtain ⟨d,v,w,e⟩ := ih k.output l
    exact ⟨d,.step k v,w,by rw [e,k.inflation.len,g]; omega⟩

def TerminalColumn (a : Graph) := (cell (normalize a) (a.length-1)).depth = 0

theorem raw_grows (s : Form a) (l : 0 < a.length)
    (u : (cell a (a.length-1)).depth ≠ 0) (n : Nat) :
    (rawFS a n).length < (rawFS a (n+1)).length := by
  have e := scope_owner_lt s.scope (by omega : a.length-1 < a.length) u
  unfold rawFS
  dsimp only
  simp only [if_neg (by simpa using u : ¬((cell a (a.length-1)).depth == 0) = true)]
  split
  · rw [Special.raw_succ,List.length_append,Special.block,List.length_map]
    rw [part_len _ (by change a.length-1 ≤ a.length; omega)]
    exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt e)
  rw [Ordinary.raw_succ,Ordinary.pending,List.length_append,List.length_append,
      Ordinary.left,List.length_map,part_len _ (by change a.length-1 ≤ a.length; omega)]
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_right _ _)
  exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt e)

theorem Next.terminal (q : Next a n b) (u : TerminalColumn a) : b = parentCut a := by
  obtain ⟨_,x,h,rfl⟩ := q
  unfold rawFS at h
  dsimp only at h
  unfold TerminalColumn at u
  rw [length_normalize,if_pos (beq_iff_eq.mpr u)] at h
  rw [h.unique (Complete.of_done (take_normalize_done a _))]
  exact cut_normalize a _

#print axioms raw_grows
#print axioms Next.terminal
#print axioms Inserts.attach
end BLBMS
