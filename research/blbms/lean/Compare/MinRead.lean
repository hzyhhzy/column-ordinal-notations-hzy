import Compare.Retrieve
/-! Existence of a least exposed holder. Its rightmost selected branch consumes the last vertex exactly. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


/-- All three fields are obtained from the direct upper-bound proof. -/
structure BasicFacts : Prop where
  all : AllNext
  std : ∀ ⦃a⦄, InTree a → Standard a
  wf : WellFounded prior

def ReadsSome (a : Graph) (P : Forest → Prop) := ∃ X, P X ∧ Picks a X

structure LeastRead (a : Graph) (P : Forest → Prop) extends Holder a where
  openEnd : Exposed a
  found : ReadsSome a P
  minimal : ∀ ⦃b⦄, Smaller a b → ReadsSome b P → False

theorem canon_norm (a : Graph) : canon (norm a)=canon a := by
  rw [(norm_clip a).canon,length_norm,cut,List.take_length]

theorem Holder.clearEnd (A : Holder a) : Holder (norm a) :=
  ⟨A.ok.norm,by rw [canon_norm];exact A.tree⟩

theorem Holder.minRead (F : BasicFacts) {P : Forest → Prop}
    (A : Holder a) (H : ReadsSome a P) :
    ∃ b, LeastRead b P ∧ (canon b=canon a ∨ Less (canon b) (canon a)) := by
  suffices ∀ t : Term, ∀ ⦃u⦄, Holder u → canon u=t.val → ReadsSome u P →
      ∃ b, LeastRead b P ∧ (canon b=t.val ∨ Less (canon b) t.val) from
    this ⟨_,F.std A.tree⟩ A rfl H
  intro t
  induction t using F.wf.induction with
  | h t ih =>
    intro u U e D
    by_cases k : ∃ b, Smaller u b ∧ ReadsSome b P
    · obtain ⟨b,s,p⟩ := k
      have w : Less (canon b) t.val := e ▸ s.less
      obtain ⟨v,r,q⟩ := ih ⟨_,F.std s.tree⟩ w s.toHolder rfl p
      refine ⟨v,r,.inr ?_⟩
      rcases q with q|q
      · rw [q];exact w
      exact q.trans w
    have L : ∀ ⦃b⦄, Smaller u b → ReadsSome b P → False := fun b s p => k ⟨b,s,p⟩
    obtain ⟨X,h,m⟩ := D
    have z := m.right U (U.retrieve F.all) fun _ s p => L s ⟨X,h,p⟩
    refine ⟨norm u,⟨U.clearEnd,norm_exposed _,⟨X,h,z⟩,?_⟩,.inl ((canon_norm _).trans e)⟩
    intro b s
    exact L ⟨s.toHolder,by rw [←canon_norm u];exact s.less⟩

theorem LeastRead.pin {P : Forest → Prop} (D : LeastRead a P) (h : P H) :
    ColPin a 0 0 H.cols :=
  fun _ _ s _ _ r => D.minimal s ⟨H,h,r⟩

theorem ColPin.terminal (D : ColPin a d t [[]]) (A : Holder a)
    (e : IsCol a t) (l : (cell a t).depth=d) : a.length=t+1 := by
  have p := e.bound
  apply Nat.le_antisymm _ p
  apply Nat.le_of_not_lt
  intro v
  have C := trimAt_clip a (t+1)
  have h : t<(trimAt a (t+1)).length := by rw [trimAt_size a p];omega
  exact D (A.short v) (Nat.le_refl _) (trimAt_keeps A.ok.1.toForm p)
    (.cons (C.col h e) ((C.depth h).symm.trans l) .nil .nil)

theorem HeadPin.terminal (D : HeadPin a t j n [(p,Tree.empty)]) (A : Holder a)
    (e : IsCol a t) (u : i∈heads a t) (l : j < i) (m : n ≤ i) (s : (cell a i).addr=p) :
    a.length=i+1 := by
  have v := (e.head u).bound
  apply Nat.le_antisymm _ v
  apply Nat.le_of_not_lt
  intro w
  have C := trimAt_clip a (i+1)
  have h : i<(trimAt a (i+1)).length := by rw [trimAt_size a v];omega
  rw [←s,C.addr h] at D
  exact D (A.short w) m (trimAt_keeps A.ok.1.toForm v)
    (.cons ((C.mem h).mp u) l (.direct (A.short w).ok.1.scope (C.head h (e.head u))) .nil .nil)

#print axioms Holder.minRead

end BLBMS
