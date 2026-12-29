import BLBMS.Scope

namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {i j k r t q : Nat}

theorem sameKey.cell (h : key a = key b) (j : Nat) :
    sameEntry (BLBMS.cell a j) (BLBMS.cell b j) := by
  have g := congrArg (fun w : List (Nat × Nat) => w[j]?) h
  simp only [key,List.getElem?_map] at g
  unfold sameEntry BLBMS.cell
  cases h₁ : a[j]? <;> cases h₂ : b[j]? <;> simp [h₁,h₂] at g ⊢ <;> exact g

theorem sameKey.depth (h : key a = key b) (j : Nat) :
    (BLBMS.cell a j).depth = (BLBMS.cell b j).depth := (sameKey.cell h j).1

theorem sameKey.owner (h : key a = key b) (j : Nat) :
    BLBMS.owner a j = BLBMS.owner b j := by
  simp only [BLBMS.owner, sameKey.depth h]

theorem sameKey.parent (h : key a = key b) (j : Nat) :
    BLBMS.parent a j = BLBMS.parent b j := by
  simp only [BLBMS.parent,visible,Cell.column,sameKey.depth h,sameKey.owner h,
    (sameKey.cell h j).2]

theorem sameKey.heads (h : key a = key b) (j : Nat) :
    BLBMS.heads a j = BLBMS.heads b j := by
  have l : a.length=b.length := by simpa using congrArg List.length h
  simp only [BLBMS.heads,past,sameKey.depth h,l]

theorem scan_mem (a : Graph) (v : Nat) :
    scan a v = parent a v ∨ scan a v ∈ heads a (parent a v) := by
  simp only [scan]
  cases h : (heads a (parent a v))[(partners a (parent a v) (owner a v) v).length]? with
  | none => exact .inl rfl
  | some z => exact .inr (List.mem_of_getElem? h)

theorem last_goal (d : check a = .done) (l : a.length = i+1)
    (c : (cell a i).column = false) :
    (cell a i).goal = parent a i ∨ (cell a i).goal ∈ heads a (parent a i) := by
  have hi : i < a.length := by omega
  have e := mismatch_none.mp (no_mismatch.mp d) i hi
  let b := forScan (a.take i) (cell a i)
  have ke : key b = key a := by
    have f : a.take (i+1) = a := List.take_of_length_le (by omega)
    rw [List.take_succ_eq_append_getElem hi] at f
    exact (show key b = key (a.take i ++ [a[i]]) from by
      simp only [b,forScan,cell,key,List.getElem?_eq_getElem hi,Option.getD_some,
        List.map_append,List.map_cons,List.map_nil]).trans (congrArg key f)
  have g : scan b i = (cell a i).goal := by
    unfold disagrees at e
    simp only [List.take_of_length_le (show a.length ≤ i+1 by omega),c] at e
    simpa [b] using e
  have m := scan_mem b i
  rw [g,sameKey.parent ke,sameKey.heads ke] at m
  exact m

theorem owner_gap (h : owner a i < j) (l : j < i) :
    (cell a i).depth ≤ (cell a j).depth := by
  let p := fun k => decide ((cell a k).depth < (cell a i).depth)
  change ((List.range i).reverse.find? p).getD 0 < j at h
  cases e : (List.range i).reverse.find? p with
  | none =>
    have z := List.find?_eq_none.mp e j (by simpa)
    simpa [p] using z
  | some u =>
    rw [e] at h
    change u < j at h
    obtain ⟨_,m,hm,g,y⟩ := List.find?_eq_some_iff_getElem.mp e
    simp at g hm
    have v := y (i-1-j) (by omega)
    have w : i-1-(i-1-j) = j := by omega
    simpa [p,w] using v

theorem head_before (s : inScope a) (l : a.length = i+1)
    (e : (cell a i).column = false) (u : q ∈ heads a (parent a i)) :
    q < owner a i := by
  obtain ⟨l₁,hq,hg⟩ := head_mem u
  have bq := Nat.lt_of_lt_of_le hq (past_le _ _)
  have hv : i < a.length := by omega
  have hvd := (head_scope s hv e).1
  obtain ⟨p,c,k⟩ := visible_mem.mp (root_address s hv e).1
  have z := k _ p (Nat.le_refl _)
  unfold Cell.column at e c
  simp at e c
  apply Nat.lt_of_not_ge
  intro f
  rcases Nat.eq_or_lt_of_le f with h|h
  · rw [←h] at hg
    omega
  · have t := past_gap p (Nat.lt_trans h hq)
    have v : q < i := by
      by_cases y : q=i
      · subst q; omega
      omega
    have g := owner_gap h v
    omega

theorem endpoint_address (s : inScope a) (h : i < a.length)
    (e : (cell a i).column = false) (u : q ∈ heads a (parent a i)) :
    (cell a q).addr < (cell a i).addr := by
  have c := (visible_mem.mp (root_address s h e).1).2.1
  have o := owner_equal u
  obtain ⟨_,d,f⟩ := head_mem u
  have l := Nat.lt_of_lt_of_le d (past_le _ _)
  have z : (cell a q).column = false := by
    unfold Cell.column at c ⊢; simp at c ⊢; omega
  have t := (head_scope s l z).2
  rw [o,(root_address s h e).2] at t
  exact t

end BLBMS
