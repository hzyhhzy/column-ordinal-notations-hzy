import BLBMS.BareEntry
/-! The canonical closed first column and subsequent terminal heads of the seeds. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


namespace Seed

def top (n : Nat) : Frame := ⟨seed n,atCol n,n==0⟩

theorem no_star (w : x < (seed n).length) : ¬marked (seed n) x := by
  have m := seed_clear n _ (List.getElem_mem w)
  unfold marked
  rw [cell_eq_get w,m]
  exact Bool.false_ne_true

theorem whole (w : x < (seed n).length) (l : 0 < x) :
    past (seed n) x = (seed n).length := by
  apply Nat.le_antisymm (past_le _ _) (Nat.le_of_not_gt ?_)
  intro h
  have d := past_depth h
  have t := past_gt w
  rw [depth h,depth w] at d
  omega

theorem good (n : Nat) : (top n).Ok := by
  have v := is_col (Nat.le_refl n)
  refine ⟨healthy n,v,?_,?_⟩
  · cases n with
    | zero => rfl
    | succ n => exact whole v.bound (by unfold top; simp only [at_succ]; omega)
  exact fun z m => no_star (Nat.lt_trans m.1 v.bound)

theorem tipHead (l : k<n) : IsHead (seed n) (2*k+2) := by
  refine ⟨by simp; omega,?_⟩
  rw [(pair l).2]; simp [Cell.column,head]

theorem topBare (k : Nat) : (top (k+1)).Bare (2*k+2) := by
  have h := tipHead (Nat.lt_succ_self k)
  have v := h.at_owner (scope _)
  rw [own h.bound (by omega)] at v
  have j : atCol (k+1) = 2*k+2-1 := by simp
  refine ⟨.inr ⟨?_,rfl,whole h.bound (by omega)⟩,h,no_star h.bound,?_⟩
  · change _ ∈ heads _ (atCol _)
    rwa [j]
  simp [top]; omega

def opened (k : Nat) : Frame := (top (k+1)).beforeAt (2*k+2)

theorem toBlank (k : Nat) : Frame.Previous (top (k+1)) (opened k) (.slot (2*k+2)) :=
  (topBare k).prev (good _)

theorem blank (k : Nat) : (opened k).Blank := by
  have w := (Frame.AtHead.mk (good _) (topBare k).2.1 (topBare k).1).prefix_len
  exact ⟨rfl,rfl,by change atCol (k+1)+1=_; rw [at_succ]; exact w.symm⟩

theorem front (k : Nat) : (opened k).a.take (opened k).tip=seed k := by
  change ((seed (k+1)).take (2*k+2)).take (atCol (k+1))=seed k
  rw [List.take_take,at_succ,Nat.min_eq_left (by omega),←seed_length k,seed_succ,
    List.take_left]
end Seed

#print axioms Seed.good
#print axioms Seed.topBare
#print axioms Seed.front
end BLBMS
