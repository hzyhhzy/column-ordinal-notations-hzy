import BLBMS.Extra

namespace BLBMS
set_option autoImplicit false
variable {a b c : Graph} {i w r x y z t n : Nat}

theorem bump_goal (h : IsHead a x) (i w : Nat) :
    (bump i w (cell a x)).goal = leap i w (dest a x) := by
  rw [bump,h.kind,leap,dest]
  simp only [Bool.false_or,decide_eq_true_eq]
  split <;> rfl

theorem bump_id (s : Form a) (l : x < i) (h : x < a.length) (w : Nat) :
    bump i w (cell a x) = cell a x := by
  rcases vertex h with e|e
  · simp [bump,e.kind]
  have k := Nat.lt_trans (s.dest_lt e) l
  unfold dest at k
  simp [bump,k]

namespace Need

theorem append (_p : Need a i) :
    (fillData a i).output = (fillData a i).staged ++
      (a.drop i).map (bump i (fillData a i).width) := by
  rw [Fill.output,Fill.staged,List.append_assoc]; rfl

theorem retains (p : Need a i) :
    Same (fillData a i).staged (fillData a i).output (i+(fillData a i).width) := by
  rw [p.append,←p.staged_len]
  exact Same.leftArg _ _

theorem unchanged (p : Need a i) : Same a (fillData a i).output i :=
  p.staged_same.trans (p.retains.down (by omega))

theorem moved (p : Need a i) (h : x < a.length) :
    cell (fillData a i).output (leap i (fillData a i).width x) =
    bump i (fillData a i).width (cell a x) := by
  rcases Nat.lt_or_ge x i with u|u
  · rw [leap_lower u,←p.unchanged.eq u,bump_id p.toForm u h]
  rw [leap_upper u,p.append]
  have q := copy_cell (g:=bump i (fillData a i).width) p.staged_len
    (Nat.le_refl a.length) u h
  rw [part,List.take_of_length_le (by simp)] at q
  exact q

theorem raised (p : Need a i) (u : i < x) (v : x < i+(fillData a i).width) :
    (cell a i).depth < (cell (fillData a i).output x).depth := by
  rw [← p.retains.eq v]
  have q := p.lt
  change x < i+(past a (scan a i)-scan a i) at v
  let j := x-(i-scan a i)
  have k : scan a i < j := by unfold j; omega
  have w : j < past a (scan a i) := by unfold j; omega
  have A := past_gap k w
  rw [show x = j+(i-scan a i) by unfold j; omega,p.staged_body k w,
    Fill.move,carry_one_depth]
  change _ < (cell a j).depth+((cell a i).depth-(cell a (scan a i)).depth)
  omega

theorem inflation (p : Need a i) :
    Inflate a (fillData a i).output i (fillData a i).width := by
  have w := p.width_pos
  refine ⟨p.toForm,p.head,w,?_,p.unchanged,?_,?_,fun _ q g => p.raised q g,?_,?_,?_,?_⟩
  · rw [p.append,List.length_append,p.staged_len,List.length_map,List.length_drop]
    have := p.head.bound; omega
  · intro x h; rw [p.moved h,bump_depth]
  · rw [← p.retains.eq (by omega : i < i+(fillData a i).width),p.staged_head]; rfl
  · intro x h; rw [p.moved h.bound,bump]; split <;> rfl
  · intro x h; rw [p.moved h.bound,bump]; split <;> rfl
  · intro x h; rw [dest,p.moved h.bound,bump_goal h]
  intro x h
  rw [p.moved h.bound,bump_depth,bump,h.kind]
  exact p.plain h

theorem output_seam (p : Need a i) :
    Seam (fillData a i).output i (i+(fillData a i).width) := by
  let w := (fillData a i).width
  have K := p.inflation
  have E := p.head
  have F := (p.head.attached p.scope).1
  have P := Nat.lt_trans (p.head.parent_lt p.scope) F
  have Q := p.dest_lt p.head
  have V : i < i+w := Nat.lt_add_of_pos_right p.width_pos
  have H := p.retains
  have y := p.stage_win.head (Nat.lt_succ_self _) p.head
  have r : Ray (fillData a i).staged i (parent a i) (scan a i) true := by
    have g := Ray.direct p.stage_coherent.toForm y
    rw [← p.stage_win.root (Nat.lt_succ_self _),p.stage_dest,
      show (cell (fillData a i).staged i).star = true from p.stage_star] at g
    exact g
  unfold Seam
  rw [←leap_at i w,K.parent E,K.goal E,leap_lower P,leap_lower Q]
  exact ⟨_,true,H.ray p.stage_coherent.toForm r V,p.earlier⟩

theorem output (p : Need a i) : Coherent (fillData a i).output := by
  have h := p.retains.take
  rw [List.take_of_length_le (Nat.le_of_eq p.staged_len)] at h
  apply p.inflation.result p.toCoherent _ p.output_seam
  rw [←h]
  exact p.stage_coherent

end Need

theorem Complete.inserts (s : Coherent a) (p : Complete a b) : Inserts a b := by
  obtain ⟨n,h⟩ := p
  induction n generalizing a with
  | zero =>
    rw [complete] at h
    split at h
    · cases h; exact .refl _
    contradiction
  | succ n ih =>
    rw [complete] at h
    split at h
    · cases h; exact .refl _
    · rename_i c q
      obtain ⟨i,p,rfl⟩ := s.insert q
      exact .step p (ih p.output h)
    contradiction

theorem Inserts.coherent (p : Inserts a b) (s : Coherent a) : Coherent b := by
  induction p with
  | refl => exact s
  | step h _ ih => exact ih h.output

theorem Complete.finished (s : Coherent a) (p : Complete a b) : Finished b :=
  ⟨(p.inserts s).coherent s,p.done⟩

theorem Finished.result (s : Finished a) (q : Next (canon a) n b) :
    ∃ c, Complete (BLBMS.rawFS (BLBMS.normalize a) n) c ∧ Finished c ∧ b = canon c := by
  obtain ⟨_,c,h,l⟩ := q
  rw [normalize_canon] at h
  exact ⟨_,h,h.finished (s.rawFS n),l⟩

theorem Standard.original (p : Standard a) : ∃ b, Finished b ∧ a = canon b := by
  obtain ⟨n,q⟩ := p
  induction q with
  | here =>
    exact ⟨_,Seed.finished _,start_eq_canon _⟩
  | @next x y m k ih =>
    obtain ⟨b,f,rfl⟩ := ih
    obtain ⟨i,k'⟩ := k
    obtain ⟨z,_,w,u⟩ := f.result k'
    exact ⟨_,w,u⟩

theorem Standard.finished (p : Standard a) : Finished (normalize a) := by
  obtain ⟨b,f,rfl⟩ := p.original
  rw [normalize_canon]
  exact f.active

end BLBMS
