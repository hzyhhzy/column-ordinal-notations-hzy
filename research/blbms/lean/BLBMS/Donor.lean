import BLBMS.Request

namespace BLBMS
set_option autoImplicit false
namespace Fill

def source (f : Fill) := f.a.take (past f.a f.d)
def step (f : Fill) := f.i - f.d
def rise (f : Fill) := (cell f.a f.t).depth - (cell f.a f.r).depth

end Fill
namespace Need
variable {a : Graph} {i x y : Nat}

theorem source_len (_p : Need a i) : (fillData a i).source.length = past a (scan a i) := by
  simp [Fill.source,fillData,Nat.min_eq_left (past_le a (scan a i))]

theorem source_same (_p : Need a i) : Same a (fillData a i).source (past a (scan a i)) :=
  (prefix_same (past_le _ _)).symm

theorem source_done (p : Need a i) : Finished (fillData a i).source := by
  have E : (fillData a i).source = (a.take i).take (past a (scan a i)) := by
    rw [List.take_take,Nat.min_eq_left (Nat.le_trans p.frozen (owner_le _ _))]; rfl
  rw [E]
  exact (Clip.take _ _).finished p.prefix

theorem source_open (p : Need a i) :
    Opening (fillData a i).source (parent a i) (scan a i) := by
  have k := past_gt p.donor_head.bound
  refine Opening.whole (p.source_same.key.col (Nat.lt_trans (head_mem p.mem).1 k)
    p.cursor.1.col) ((p.source_same.key.mem k).mp p.mem) ?_
  exact past_take _ _ _ (Nat.le_refl _)

theorem root_depth (p : Need a i) :
    (cell a (owner a i)).depth = (cell a (parent a i)).depth+(fillData a i).rise := by
  have e := visible_depth (root_address p.scope p.head.bound p.head.kind).1
  unfold Fill.rise fillData; dsimp; omega

theorem addr_eq (p : Need a i) : (cell a i).addr = height a (parent a i) :=
  (root_address p.scope p.head.bound p.head.kind).2.symm

theorem donor_depth (p : Need a i) :
    (cell a i).depth = (cell a (scan a i)).depth+(fillData a i).rise := by
  have k := (head_scope p.scope p.head.bound p.head.kind).1
  have l := (head_mem p.mem).2.2
  have g := p.root_depth
  omega

theorem step_eq (p : Need a i) : scan a i + (fillData a i).step = i :=
  Nat.add_sub_of_le (Nat.le_of_lt p.lt)

theorem stage_win (p : Need a i) : Window a (fillData a i).staged (i+1) := by
  have h := p.staged_head
  have l := p.staged_same
  refine ⟨p.head.bound,by rw [p.staged_len];have := p.width_pos;omega,?_,?_⟩ <;>
    intro x k <;> rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ k) with rfl|k'
  · rw [h]; rfl
  · rw [l.eq k']
  · rw [h]; rfl
  rw [l.eq k']

theorem stage_link (p : Need a i) : Link (fillData a i).staged i := by
  have H := p.stage_win
  have k := Nat.lt_succ_self i
  have e : dest (fillData a i).staged i = scan a i := by rw [dest,p.staged_head]; rfl
  have L := Nat.lt_of_le_of_lt p.frozen (Nat.lt_succ_of_lt (p.head.attached p.scope).1)
  constructor
  · rw [←H.root k,e]; exact H.slot (Nat.lt_succ_of_lt p.lt) p.cursor.1
  · rw [e,← H.own k]; exact p.before
  · rw [e,← H.root k]; exact fun h => (p.earlier.1 h).elim
  rw [e,← H.root k,←H.own k,←H.past_eq L]
  exact fun _ => ⟨p.earlier.1,p.frozen⟩

theorem stage_open (p : Need a i) :
    Opening (fillData a i).staged (owner a i) i := by
  have v := (p.head.attached p.scope).1
  have s := p.staged_same
  have u : Same (a.take i) (fillData a i).staged i :=
    (prefix_same (Nat.le_of_lt p.head.bound)).trans s
  have k := (head_scope p.scope p.head.bound p.head.kind).1
  have L : (a.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt p.head.bound)]
  have q := past_take a i _ (Nat.le_of_lt (p.head.attached p.scope).2)
  have W := p.stage_win
  refine Opening.extend u L ((prefix_same (Nat.le_of_lt p.head.bound)).symm.key.col v
    (p.head.ownerCol p.scope)) (q.trans L) ?_ ?_
  · intro _
    rw [←s.key.depth v,← W.depth (Nat.lt_succ_self _),k]
    exact Nat.le_refl _
  intro j b e
  rw [←s.key.depth v]
  rcases Nat.eq_or_lt_of_le b with rfl|b
  · rw [← W.depth (Nat.lt_succ_self _)]; omega
  have l := p.lt
  rw [p.staged_len] at e
  change j < i+(past a (scan a i)-scan a i) at e
  let x := j-(i-scan a i)
  have X : scan a i < x := by unfold x; omega
  have Y : x < past a (scan a i) := by unfold x; omega
  rw [show j = x+(i-scan a i) by unfold x; omega,p.staged_body X Y,Fill.move,carry_one_depth]
  have A := past_gap X Y
  have B := p.donor_depth
  have C : (cell a i).depth - (cell a (scan a i)).depth = (fillData a i).rise := by omega
  dsimp only [fillData]
  omega

theorem mount (p : Need a i) :
    Mount (fillData a i).source (fillData a i).staged (parent a i) (scan a i)
      (owner a i) (fillData a i).step (fillData a i).rise := by
  have S := p.source_same
  have T := p.staged_same
  have v := (p.head.attached p.scope).1
  have D := past_gt p.donor_head.bound
  have A := (head_mem p.mem).1
  refine ⟨p.source_open,by rw [p.step_eq]; exact p.stage_open,?_,?_,?_⟩
  · rw [p.staged_len,p.source_len]
    change i+(past a (scan a i)-scan a i) = _ + (i-scan a i)
    have := p.lt; omega
  · rw [← S.key.depth (Nat.lt_trans A D),← T.key.depth v,p.root_depth]
  intro x e h
  rw [p.source_len] at h
  rw [← S.key.depth h]
  rcases Nat.eq_or_lt_of_le e with rfl|w
  · rw [p.step_eq,←p.stage_win.depth (Nat.lt_succ_self _)]
    exact p.donor_depth
  change (cell _ (x+(i-scan a i))).depth = _
  rw [p.staged_body w h,Fill.move,carry_one_depth]
  have Q := p.donor_depth
  change (cell a x).depth + ((cell a i).depth - (cell a (scan a i)).depth) = _
  omega

theorem shift_early {a : Graph} (i : Nat) (p : x < parent a i) :
    (fillData a i).shift x = x := by simp [Fill.shift,fillData,p]

theorem shift_base (a : Graph) (i : Nat) : (fillData a i).shift (parent a i) = owner a i := by
  simp [Fill.shift,fillData]

theorem shift_after (p : Need a i) (l : scan a i ≤ x) :
    (fillData a i).shift x = x+(fillData a i).step := by
  have w := Nat.lt_of_lt_of_le (head_mem p.mem).1 l
  have u : (x == parent a i) = false := by simp [Nat.ne_of_gt w]
  simp [Fill.shift,fillData,Fill.step,l,u,Nat.not_lt.mpr (Nat.le_of_lt w)]
  have := p.lt; omega

theorem shift_partner (_p : Need a i) (l : x < scan a i)
    (m : x ∈ heads (fillData a i).source (parent a i)) :
    (fillData a i).shift x = matchAt a (parent a i) (owner a i) i x := by
  have w := (head_mem m).1
  have u : (x == parent a i) = false := by simp [Nat.ne_of_gt w]
  simp [Fill.shift,fillData,Nat.not_le.mpr l,u,Nat.not_lt.mpr (Nat.le_of_lt w)]

end Need
end BLBMS
