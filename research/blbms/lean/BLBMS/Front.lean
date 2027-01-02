import BLBMS.Truncation

namespace BLBMS
set_option autoImplicit false

/-- v is the first new vertex following the frozen prefix p. -/
def Front (p a : Graph) (z : Cell) : Prop := ∃ s, a = p ++ z :: s

def sameEntry (z y : Cell) := z.depth = y.depth ∧ z.addr = y.addr

def earlier (z y : Cell) := precedes (z.depth,z.addr) (y.depth,y.addr)

variable {a b c p : Graph} {x y z : Cell}

theorem sameEntry.refl (x : Cell) : sameEntry x x := ⟨rfl,rfl⟩

theorem sameEntry.trans (e : sameEntry x y) (h : sameEntry y z) : sameEntry x z :=
  ⟨e.1.trans h.1,e.2.trans h.2⟩

theorem sameEntry.earlier_of (e : sameEntry y x) (h : earlier x z) : earlier y z := by
  unfold earlier
  rw [e.1,e.2]
  exact h

theorem Front.extend (e : Front p a z) (q : a <+: b) : Front p b z := by
  obtain ⟨s,rfl⟩ := q
  obtain ⟨t,rfl⟩ := e
  exact ⟨t ++ s, by simp⟩

theorem Front.of_take {i : Nat} (e : a.take i = p) (l : i < a.length) :
    Front p a (cell a i) := by
  subst p
  refine ⟨a.drop (i+1),?_⟩
  rw [cell, List.getElem?_eq_getElem l, Option.getD_some]
  conv => lhs; rw [←List.take_append_drop i a,List.drop_eq_getElem_cons l]

theorem Front.prefix (e : Front p a z) : p <+: a := by
  obtain ⟨s,rfl⟩ := e; exact ⟨_,rfl⟩

theorem Front.cell_eq (e : Front p a z) : cell a p.length = z := by
  obtain ⟨s,rfl⟩ := e; simp [cell]

theorem Front.less (e : Front p a x) (f : Front p b y) (u : earlier x y) :
    Less a b := by
  obtain ⟨s,rfl⟩ := e
  obtain ⟨t,rfl⟩ := f
  unfold Less key
  rw [List.map_append,List.map_append,List.map_cons,List.map_cons]
  generalize List.map _ p = l
  induction l with
  | nil => exact .rel u
  | cons i l ih => exact .cons ih

theorem Fill.place_front (f : Fill) (h : Front p a z) (l : p.length ≤ f.i)
    (t : f.i < a.length) (j : f.a = a.take (f.i+1)) :
    ∃ y, Front p (f.place a) y ∧ sameEntry y z := by
  rcases Nat.eq_or_lt_of_le l with w|w
  · refine ⟨f.fresh,?_,?_⟩
    · obtain ⟨s,rfl⟩ := h
      refine ⟨(part f.a (f.d+1) (past f.a f.d)).map f.move ++
        ((p ++ z :: s).drop f.i).map (bump f.i f.width),?_⟩
      simp [place, ←w, block]
    · unfold fresh
      rw [j,←w]
      obtain ⟨s,rfl⟩ := h
      simp [sameEntry,cell,head]
  obtain ⟨s,rfl⟩ := h
  have h₁ : p ++ [z] <+: p ++ z :: s := ⟨s,by simp⟩
  have h₂ := f.place_prefix h₁ (by simp; omega)
  obtain ⟨t,ht⟩ := h₂
  exact ⟨z,⟨t,by simpa using ht.symm⟩,sameEntry.refl _⟩

theorem Complete.front (k : Complete a b) (c : check p = .done) (e : Front p a z) :
    ∃ y, Front p b y ∧ sameEntry y z := by
  obtain ⟨n,h⟩ := k
  induction n generalizing a z with
  | zero =>
    simp only [complete] at h
    split at h
    · cases h; exact ⟨_,e,sameEntry.refl _⟩
    · contradiction
  | succ n ih =>
    simp only [complete] at h
    split at h
    · cases h; exact ⟨_,e,sameEntry.refl _⟩
    · rename_i d h'
      obtain ⟨i,u,_,rfl⟩ := check_insert h'
      have l : p.length ≤ i := by
        apply Nat.le_of_not_lt
        intro l
        obtain ⟨s,rfl⟩ := e
        have x := (mismatch_spec.mp u).1
        rw [disagrees_append l] at x
        exact mismatch_none.mp (no_mismatch.mp c) i l x
      obtain ⟨y,f,w⟩ := (request a i).place_front e l (mismatch_lt u) rfl
      obtain ⟨z',f',w'⟩ := ih f h
      exact ⟨_,f',w'.trans w⟩
    · contradiction

theorem normal_key_lt {a b : Graph} (h : Less a (normalize b)) :
    Less (canon a) b := by simpa [Less] using h

theorem Complete.below_old_head {u : Graph} {i : Nat}
    (l : i < a.length) (done : check a = .done)
    (e : Front (a.take i) b x) (f : earlier x (cell a i)) (k : Complete b u) :
    Less u a := by
  obtain ⟨y,p,d⟩ := k.front (check_prefix done (List.take_prefix i a)) e
  exact p.less (.of_take rfl l) (d.earlier_of f)

end BLBMS
