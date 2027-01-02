import BLBMS.Donor
namespace BLBMS.Need
set_option autoImplicit false

variable {a : Graph} {i x y z : Nat}

theorem stage_star (p : Need a i) : marked (fillData a i).staged i := by
  rw [marked,p.staged_head]; rfl

theorem stage_dest (p : Need a i) : dest (fillData a i).staged i = scan a i := by
  rw [dest,p.staged_head]; rfl

theorem stage_bridge (p : Need a i) (m : x ∈ heads (fillData a i).source (parent a i))
    (h : x < scan a i) :
    let f := fillData a i
    f.shift x ∈ heads f.staged (owner a i) ∧ f.shift x < i ∧
      Ray f.staged (f.shift x) (parent a i) x true := by
  have k := (p.source_same.key.mem (Nat.lt_trans h (past_gt p.donor_head.bound))).mpr m
  obtain ⟨u,l,g⟩ := p.bridge k h
  dsimp only
  rw [p.shift_partner h m]
  exact ⟨(p.staged_same.key.mem l).mp u,l,p.staged_same.ray p.toForm g l⟩

theorem trans (p : Need a i) :
    Transport (fillData a i).source (fillData a i).staged (parent a i) (scan a i)
      (owner a i) (fillData a i).step (fillData a i).rise (fillData a i).shift := by
  have S := p.source_same
  have T := p.staged_same
  have w := p.lt
  have d := past_gt p.donor_head.bound
  have j := p.step_eq
  refine ⟨⟨p.mount,(S.symm.down (Nat.le_of_lt d)).trans (T.down (Nat.le_of_lt w)),
    Nat.le_of_lt (p.head.parent_lt p.scope),fun _ h => shift_early i h,
    shift_base a i,fun _ h => p.shift_after h,?_,?_⟩,?_,p.source_done.toForm⟩
  · intro x m h
    rw [j]; exact p.stage_bridge m h
  · intro x y v u k h
    have X := (S.key.mem (by omega : x < past a (scan a i))).mpr v
    have Y := (S.key.mem (by omega : y < past a (scan a i))).mpr u
    rw [p.shift_partner (Nat.lt_trans k h) v,p.shift_partner h u]
    obtain ⟨l,_,L⟩ := p.bridge X (Nat.lt_trans k h)
    obtain ⟨m,_,M⟩ := p.bridge Y h
    exact (p.prior_iff (p.head.ownerCol p.scope) l m L M).mpr
      ⟨(Nat.ne_of_lt (head_mem v).1).symm,.inr k⟩
  right
  rw [← T.key.vis (p.head.attached p.scope).1]
  exact (root_address p.scope p.head.bound p.head.kind).1

theorem body (p : Need a i) (u : scan a i < x) (v : IsHead (fillData a i).source x) :
    let f := fillData a i
    Carried f.source f.staged (parent a i) (owner a i) f.step x f.shift := by
  have g := v.bound
  rw [p.source_len] at g
  have h := p.source_same.eq g
  have N := Nat.lt_trans (head_mem p.mem).1 (past_gt p.donor_head.bound)
  have P : (cell a i).addr = height (fillData a i).source (parent a i) := by
    rw [p.addr_eq,height,p.source_same.key.vis N]; rfl
  have R := p.staged_same.key.vis (p.head.attached p.scope).1
  dsimp only
  have E : cell (fillData a i).staged (x+(fillData a i).step) =
      (fillData a i).move (cell a x) := p.staged_body u g
  have Q : (cell a x).column = false := by rw [h]; exact v.kind
  constructor
  · rw [Updated,E,Fill.move,carry,if_neg Nat.one_ne_zero,Q,←P,
      show height (fillData a i).staged (owner a i) = height a (owner a i)
        from congrArg List.length R.symm,←h]
    simp only [Bool.false_eq_true,if_false,Nat.one_mul]
    rfl
  · rw [dest,E,Fill.move,carry,if_neg Nat.one_ne_zero,Q,h]; rfl
  · rw [E,Fill.move,carry,if_neg Nat.one_ne_zero,Q,h]; rfl

theorem lift (p : Need a i) :
    let f := fillData a i
    Ray f.staged i (f.shift (parent f.source (scan a i)))
      (f.shift (dest f.source (scan a i))) (cell f.source (scan a i)).star := by
  have R := p.donor_head
  have U := R.parent_lt p.scope
  have V := (p.link R).pastTarget
  rw [owner_equal p.mem] at U V
  have D := past_gt R.bound
  dsimp only
  rw [←p.source_same.key.root D,←p.source_same.dest D,←p.source_same.eq D,
    shift_early i U,shift_early i V]
  apply Ray.hop_star (p.stage_win.head (Nat.lt_succ_self _) p.head) p.stage_star
  rw [p.stage_dest]
  exact p.staged_same.ray p.toForm (Ray.direct p.toForm R) p.lt

theorem seam (p : Need a i) (l : x < i)
    (q : NextHead (fillData a i).staged (owner a i) x i) :
    Seam (fillData a i).staged x i := by
  have h : NextHead a (owner a i) x i := by
    refine ⟨(p.staged_same.key.mem l).mpr q.1,p.head.at_owner p.scope,l,?_⟩
    intro j m w
    exact Nat.le_of_not_gt fun v => Nat.not_le_of_lt v
      (q.2.2.2 _ ((p.staged_same.key.mem v).mp m) w)
  obtain ⟨z,g,d⟩ := p.toward h
  unfold Seam
  rw [← p.stage_win.root (Nat.lt_succ_self _),p.stage_dest]
  exact ⟨_,true,p.staged_same.ray p.toForm g l,d⟩

theorem paste (p : Need a i) :
    Paste (fillData a i).source (fillData a i).staged (parent a i) (scan a i)
      (owner a i) (fillData a i).step (fillData a i).rise (fillData a i).shift := by
  have H := p.source_same
  have A := past_gt p.donor_head.bound
  have R := p.step_eq
  refine ⟨p.trans,p.source_done.toCoherent,?_,?_,?_,?_⟩
  · rw [R,← p.staged_same.take]; exact p.prefix.toCoherent
  · intro x l e
    have W := e.bound
    rw [p.source_len] at W
    have g : scan a i < x := Nat.lt_of_le_of_ne l fun y =>
      (H.key.head A p.donor_head).not_col (y.symm ▸ e)
    have b := H.symm.key.col W e
    have k : cell (fillData a i).staged (x+(fillData a i).step) =
        (fillData a i).move (cell a x) := p.staged_body g W
    rw [k,Fill.move,carry,if_neg Nat.one_ne_zero,b.kind]; rfl
  · intro x l e
    rcases Nat.eq_or_lt_of_le l with rfl|g
    · right; rw [R]
      exact ⟨rfl,(p.stage_win.scope p.scope (Nat.lt_succ_self _)).2,p.stage_link,p.lift⟩
    exact .inl (p.body g e)
  rw [R]
  exact fun _ => p.seam

theorem stage_coherent (p : Need a i) : Coherent (fillData a i).staged := p.paste.result

end BLBMS.Need
