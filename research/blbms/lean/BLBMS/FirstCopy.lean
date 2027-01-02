import BLBMS.Endpoint

namespace BLBMS
set_option autoImplicit false

variable {a u : Graph} {i j v : Nat}

theorem cell_at (a : Graph) {i : Nat} (h : i < a.length) : cell a i = a[i] := by
  simp [cell,h]

theorem part_cons (h : i < j) (l : j ≤ a.length) :
    ∃ s, part a i j = cell a i :: s := by
  have t := Nat.lt_of_lt_of_le h l
  refine ⟨(a.drop (i+1)).take (j-(i+1)),?_⟩
  unfold part
  rw [cell_at a t,List.drop_eq_getElem_cons t,
      show j-i = (j-(i+1))+1 by omega, List.take_succ_cons]

theorem completed_shorter {k : Nat} (d : check a = .done) (l : k < a.length)
    (h : Complete (a.take k) u) : Less u a := by
  have e := h.unique (.of_done (check_prefix d (List.take_prefix _ _)))
  rw [e]
  exact proper_prefix (key_prefix (List.take_prefix ..)) (by simp; omega)

theorem carry_one_depth (r dist deep : Nat) (f : Nat → Nat) (z : Cell) :
    (carry r dist deep 1 f z).depth = z.depth + deep := by
  simp only [carry,Nat.one_ne_zero,if_false,Nat.one_mul]
  split <;> rfl

theorem carry_one_addr {r : Nat} (dist deep : Nat) (f : Nat → Nat) {z : Cell}
    (h : z.column = false) (l : z.addr < r) :
    (carry r dist deep 1 f z).addr = z.addr := by
  simp [carry,h,Nat.not_le_of_lt l]

namespace Ordinary

variable {o : Ordinary}

theorem front_right (k : Nat) (h : o.q < o.t) (l : o.t ≤ o.v) (b : o.v ≤ o.a.length) :
    Front (o.a.take o.v) (o.raw (k+1)) (o.move 1 (cell o.a o.q)) := by
  apply Front.extend _ (o.nested (show 1 ≤ k+1 by omega))
  obtain ⟨s,e⟩ := part_cons h (Nat.le_trans l b)
  rw [raw_succ,pending_zero o l]
  exact ⟨s.map (o.move 1), by simp only [right,e,List.map_cons,Nat.zero_add]⟩

theorem raw_one_end (h : o.q = o.t) (l : o.t ≤ o.v) :
    o.raw 1 = o.a.take o.v := by
  rw [raw_succ,pending_zero o l]
  simp [right,h,part]

theorem front_left (k : Nat) (h : o.q = o.t) (l : o.t < o.v) (b : o.v ≤ o.a.length) :
    Front (o.a.take o.v) (o.raw (k+2)) (o.move 1 (cell o.a o.t)) := by
  apply Front.extend _ (o.nested (show 2 ≤ k+2 by omega))
  obtain ⟨s,e⟩ := part_cons l b
  rw [raw_succ,pending,raw_one_end h (Nat.le_of_lt l), List.append_assoc]
  exact ⟨s.map (o.move 1) ++ o.right 1,by simp only [left,e,List.map_cons,List.cons_append]⟩

theorem move_depth (o : Ordinary) (i : Nat) :
    (o.move 1 (cell o.a i)).depth =
    (cell o.a i).depth + ((cell o.a o.t).depth - (cell o.a o.r).depth) :=
  carry_one_depth _ _ _ _ _

end Ordinary

theorem goal_choice (a : Graph) :
    (ordinaryData a).q = if (cell a (a.length-1)).goal == parent a (a.length-1)
      then past a (parent a (a.length-1)) else (cell a (a.length-1)).goal := rfl

theorem root_order {o : Ordinary} (p : o = ordinaryData a) (s : inScope a)
    (l : a.length = o.v+1) (e : (cell a o.v).column = false) :
    o.t < o.v ∧ (cell a o.t).depth + 1 = (cell a o.v).depth ∧
    (cell a o.r).depth ≤ (cell a o.t).depth ∧ (cell a o.r).column := by
  subst o
  change owner a _ < _ ∧ _ ∧ _ ∧ _
  have g := (head_scope s (i:=(ordinaryData a).v) (by omega) e).1
  have q := (root_address s (i:=(ordinaryData a).v) (by omega) e).1
  obtain ⟨h,c,d⟩ := visible_mem.mp q
  have z := d _ h (Nat.le_refl _)
  exact ⟨owner_lt (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) h) (owner_le _ _)),g,z,c⟩

theorem moved_head_lt {o : Ordinary} (p : o = ordinaryData a) (s : inScope a)
    (l : a.length = o.v+1) (e : (cell a o.v).column = false)
    (q : o.q ∈ heads a o.r) :
    earlier (o.move 1 (cell a o.q)) (cell a o.v) := by
  obtain ⟨_,d,r,c⟩ := root_order p s l e
  have w := (head_mem q).2.2
  have j := endpoint_address s (i:=o.v) (q:=o.q) (by omega) e (by subst o; exact q)
  have u : (cell a o.q).column = false := by
    unfold Cell.column at c ⊢; simp at c ⊢; omega
  have oa : o.a = a := by rw [p]; rfl
  have z := o.move_depth o.q
  rw [oa] at z
  refine Or.inr ⟨by dsimp; omega,?_⟩
  change (o.move 1 (cell a o.q)).addr < (cell a o.v).addr
  simp only [Ordinary.move,oa]
  rw [carry_one_addr _ _ _ u j]
  exact j

theorem moved_end_lt {o : Ordinary} (p : o = ordinaryData a) (s : inScope a)
    (l : a.length = o.v+1) (e : (cell a o.v).column = false)
    (q : o.q = past a o.r) (w : o.q ≤ o.t) :
    earlier (o.move 1 (cell a o.q)) (cell a o.v) := by
  obtain ⟨h,d,_,_⟩ := root_order p s l e
  have k := past_depth (a:=a) (r:=o.r) (by omega)
  rw [←q] at k
  have oa : o.a = a := by rw [p]; rfl
  have z := o.move_depth o.q
  rw [oa] at z
  exact Or.inl (by dsimp; omega)

end BLBMS
