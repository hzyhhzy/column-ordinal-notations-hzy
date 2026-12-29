import Compare.MinRead
/-! An extra empty column forces a physical final column on a minimal reading. The preceding payload remains readable on its exact prefix. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


theorem ColPin.final_empty (P : ColPin a d t (X++[[]])) (A : Holder a)
    (f : PickCols a d t (X++[[]])) (l : t≤n) (v : BelowDepth a n d) :
    ∃ y, t≤y ∧ y<n ∧ a.length=y+1 ∧ IsCol a y ∧ (cell a y).depth=d ∧
      PickCols (a.take y) d t X := by
  induction X generalizing t with
  | nil =>
    obtain ⟨e,h,_⟩ := f.first
    exact ⟨t,Nat.le_refl _,(low_past e h l v).1,P.terminal A e h,e,h,.nil⟩
  | cons Q X ih =>
    obtain ⟨e,h,w,g⟩ := f.first
    obtain ⟨y,k,m,b,c,s,u⟩ := ih (P.tail e h w (by simp)) g (low_past e h l v).2
    have L := Nat.lt_of_lt_of_le (past_gt e.bound) k
    have T := (prefix_same (Nat.le_of_lt c.bound)).symm.keeps A.ok.1.toForm
    refine ⟨y,Nat.le_of_lt L,m,b,c,s,.cons (T.col L e)
      ((T.depth L).symm.trans h) (T.line w e k) ?_⟩
    cases X with
    | nil => exact .nil
    | cons U X =>
      have r := u.first.1.bound
      rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt c.bound)] at r
      rwa [←T.past_eq r]

theorem ColPin.extra_owner (P : ColPin a ((cell a i).depth+1) (i+1) (X++[[]]))
    (A : Holder a) (e : IsHead a i)
    (f : PickCols a ((cell a i).depth+1) (i+1) (X++[[]])) :
    ∃ y, a.length=y+1 ∧ IsCol a y ∧ (cell a y).depth≠0 ∧
      owner a y=i ∧ i<y ∧ PickCols (a.take y) ((cell a i).depth+1) (i+1) X := by
  obtain ⟨y,k,m,b,c,s,u⟩ := P.final_empty A f (past_gt e.bound)
    (fun v => Nat.lt_succ_of_le (past_depth v))
  exact ⟨y,b,c,by omega,owner_equal (head_spec.mpr ⟨⟨k,m⟩,s⟩),k,u⟩

theorem Smaller.backward (s : Smaller b a) {c : Graph} (h : canon b=canon c ∨ Less (canon b) (canon c)) :
    Smaller c a := by
  refine ⟨s.toHolder,?_⟩
  rcases h with e|w
  · rw [←e];exact s.less
  exact s.less.trans w

theorem Holder.leastPick (A : Holder a) (F : BasicFacts) (q : Picks a H) :
    ∃ b, Holder b ∧ Exposed b ∧ Picks b H ∧ ColPin b 0 0 H.cols ∧
      (canon b=canon a ∨ Less (canon b) (canon a)) := by
  obtain ⟨b,D,v⟩ := A.minRead F (P:=fun E => E=H) ⟨H,rfl,q⟩
  obtain ⟨_,rfl,g⟩ := D.found
  exact ⟨b,D.toHolder,D.openEnd,g,D.pin rfl,v⟩

theorem Holder.shorter_cols (A : Holder a) (F : BasicFacts)
    (q : Picks a (.node (H.cols++[[]]))) : ∃ b, Smaller a b ∧ Picks b H := by
  obtain ⟨b,D,_,w,P,v⟩ := A.leastPick F q
  obtain ⟨y,_,_,_,c,dp,u⟩ := ColPin.final_empty (X:=H.cols) P D w
    (Nat.zero_le b.length) (fun h => (Nat.lt_irrefl _ h).elim)
  have J := D.short c.bound
  refine ⟨_,Smaller.backward (b:=b) (a:=b.take y) ?_ v,u⟩
  have h : Safe b y := fun x u _ => past_min u c.bound (by omega)
  refine ⟨⟨⟨D.ok.1.take h (Nat.le_of_lt c.bound),(Clip.take b y).finished D.ok.2⟩,?_⟩,?_⟩

  · rw [show canon (b.take y)=canon (trimAt b y) from (canon_norm _).symm]
    exact J.tree
  rw [show canon (b.take y)=canon (trimAt b y) from (canon_norm _).symm]
  exact J.less

end BLBMS
