import BLBMS.Need
/-! The concrete request on the read prefix has exactly the effect of
the simpler full-graph operation, even on its copied internal cells. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {i j x k n : Nat}

theorem Same.part (u : Same a b n) (h : j ≤ n) (i : Nat) :
    BLBMS.part a i j = BLBMS.part b i j := by
  have y := Nat.le_trans h u.left
  have v := Nat.le_trans h u.right
  apply List.ext_getElem (by rw [part_len _ y,part_len _ v])
  intro k m G
  have e := m
  rw [part_len _ y] at e
  rw [←cell_eq_get m,←cell_eq_get G]
  rw [show k = i+k-i by omega,part_cell _ y (by omega) (by omega),
    part_cell _ v (by omega) (by omega),u.eq (by omega)]

theorem Need.same_block (p : Need a i) : (request a i).block = (fillData a i).block := by
  have L := Nat.lt_succ_of_lt (p.head.attached p.scope).1
  have h := p.same
  have g := (Nat.lt_succ_of_lt p.lt)
  have z := Nat.le_trans p.frozen (Nat.le_of_lt L)
  have k : (request a i).i = i := rfl
  have v : (request a i).fresh = (fillData a i).fresh := by
    dsimp only [Fill.fresh]
    rw [k,←h.eq (Nat.lt_succ_self _),p.same_d]; rfl
  have f : (request a i).move = (fillData a i).move := by
    dsimp only [Fill.move]
    rw [p.shift,k,p.same_t,p.same_d,←h.eq g,←h.eq (Nat.lt_succ_self _),
      ←h.key.vis L]; rfl
  rw [Fill.block,v,f,p.same_past,p.same_d,← h.part z]
  rfl

theorem Need.place (p : Need a i) :
    (request a i).place a = (fillData a i).output := by
  have w : (request a i).width = (fillData a i).width := by
    rw [Fill.width,p.same_past,p.same_d]; rfl
  rw [Fill.place,p.same_block,w]; rfl

theorem Need.mismatch (p : Need a i) : BLBMS.mismatch a = some i := by
  refine mismatch_spec.mpr ⟨p.diff,p.head.bound,?_⟩
  intro j l m
  have v := disagree_head (Nat.lt_trans l p.head.bound) m
  exact ((p.prior.mono (Nat.le_of_lt l)).agrees p.toCoherent v).mpr
    (p.prior (v.ownerCol p.scope) (v.at_owner p.scope) l) m

theorem Need.check (p : Need a i) : BLBMS.check a = .insert (fillData a i).output := by
  simp [BLBMS.check,p.mismatch,p.allowed,p.place]

theorem Coherent.insert (u : Coherent a) (h : check a = .insert b) :
    ∃ i, Need a i ∧ b = (fillData a i).output := by
  obtain ⟨i,k,_,w⟩ := check_insert h
  have p := u.need k
  exact ⟨i,p,w.trans p.place⟩

/-- Replay a finite, successful sequence of genuine insertion events. -/
inductive Inserts : Graph → Graph → Prop
  | refl (a : Graph) : Inserts a a
  | step {a : Graph} {i : Nat} {b : Graph} : Need a i → Inserts (fillData a i).output b → Inserts a b

theorem Need.prefix (p : Need a i) : Finished (a.take i) := by
  have C := (Clip.take a i).coherent p.toCoherent
  refine ⟨C,no_mismatch.mpr (mismatch_none.mpr ?_)⟩
  intro j l
  have u := (mismatch_spec.mp p.mismatch).2.2
  have v : j < i := by rw [List.length_take] at l; omega
  have k := u j v
  rwa [← List.take_append_drop i a,disagrees_append l] at k

namespace Fill
def staged (f : Fill) := f.a.take f.i ++ f.block
end Fill

namespace Need

theorem block_len (p : Need a i) :
    (fillData a i).block.length = (fillData a i).width := by
  rw [Fill.block,List.length_cons,List.length_map,part_len _ (past_le _ _),Fill.width]
  change past a (scan a i) - (scan a i+1)+1 = past a (scan a i) - scan a i
  have := past_gt p.donor_head.bound
  omega

theorem staged_len (p : Need a i) :
    (fillData a i).staged.length = i+(fillData a i).width := by
  rw [Fill.staged,List.length_append,p.block_len]
  simp [fillData,Nat.min_eq_left (Nat.le_of_lt p.head.bound)]

theorem staged_same (p : Need a i) : Same a (fillData a i).staged i := by
  have k := (prefix_same (Nat.le_of_lt p.head.bound)).symm
  have w := Same.leftArg (a.take i) (fillData a i).block
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt p.head.bound)] at w
  exact k.trans w

theorem staged_head (p : Need a i) : cell (fillData a i).staged i = (fillData a i).fresh := by
  have h : (a.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt p.head.bound)]
  change cell (a.take i ++ (fillData a i).fresh :: _) i = _
  unfold cell
  rw [List.getElem?_append_right (by omega)]
  simp [h]

theorem staged_body (p : Need a i) (u : scan a i < x) (v : x < past a (scan a i)) :
    cell (fillData a i).staged (x+(i-scan a i)) = (fillData a i).move (cell a x) := by
  let f := fillData a i
  let n := i-scan a i
  have Z := p.lt
  have h : (a.take i ++ [f.fresh]).length = scan a i+1+n := by
    simp [Nat.min_eq_left (Nat.le_of_lt p.head.bound),n]; omega
  have t := copy_cell (g:=f.move) h (past_le a (scan a i)) u v
  rw [List.append_assoc,List.singleton_append] at t
  exact t

end Need
end BLBMS
