import BLBMS.Synchronize

/-! From local cut properties to the full generated order.  Strict
truncations here belong to the auxiliary relation Move only. Neither the
term type nor the actual fundamental sequence relation is enlarged. -/
namespace BLBMS
set_option autoImplicit false

def Short (p a : Graph) : Prop := Prefix p a ∧ p.length < a.length

def Move (b a : Graph) : Prop := Step b a ∨ Short b a

/-- A descending path with arbitrary finite length. -/
inductive Reach : Graph → Graph → Prop
  | here (a : Graph) : Reach a a
  | more {a b c : Graph} : Move b a → Reach b c → Reach a c

def Accessible (a : Graph) : Prop := Acc Move a
def InTree (a : Graph) : Prop := ∃ n, Reach (start n) a

def parentCut (a : Graph) := cut (a.length - 1) a

/-- A child either closes an earlier prefix, or it retains the whole
prefix obtained by erasing the last vertex. -/
def Straddles (a b : Graph) : Prop := Prefix b a ∨ Prefix (parentCut a) b

def LocalLaw : Prop :=
  ∀ {a b}, InTree a → Step b a → Less b a ∧ Straddles a b

section
variable {a b c d p q : Graph}

theorem Reach.single (e : Move b a) : Reach a b := .more e (.here _)

theorem Reach.trans (h : Reach a b) (g : Reach b c) : Reach a c := by
  induction h with
  | here => exact g
  | more s _ ih => exact .more s (ih g)

theorem Reach.along (h : Path a b) : Reach a b := by
  induction h with
  | here => exact .here _
  | next _ s ih => exact ih.trans (.single (.inl s))

theorem Move.canon (m : Move b a) : BLBMS.canon b = b := by
  rcases m with ⟨n,h⟩|⟨p,_⟩
  · exact h.canonical
  · exact p.canonical

theorem Reach.end_canon (h : Reach a b) (v : canon a = a) : canon b = b := by
  induction h with
  | here => exact v
  | more e _ ih => exact ih e.canon

theorem InTree.canon (v : InTree a) : BLBMS.canon a = a := by
  obtain ⟨n,h⟩ := v
  exact h.end_canon (canon_start n)

theorem InTree.sub (v : InTree a) (h : Reach a b) : InTree b := by
  obtain ⟨n,p⟩ := v
  exact ⟨n,p.trans h⟩

theorem InTree.down (v : InTree a) (h : Move b a) : InTree b :=
  v.sub (.single h)

theorem Standard.tree (p : Standard a) : InTree a := by
  obtain ⟨n,h⟩ := p
  exact ⟨n,.along h⟩

theorem Prefix.reachable (h : Prefix p a) (v : canon a = a) : Reach a p := by
  rcases Nat.eq_or_lt_of_le h.len with e|l
  · rw [h.eq e v]
    exact .here _
  · exact .single (.inr ⟨h,l⟩)

theorem Prefix.shorter (h : Prefix p a) (l : p.length < a.length) :
    Prefix p (parentCut a) :=
  h.linear ⟨_,rfl⟩ (by simp [parentCut]; omega)

theorem Prefix.either (h : Prefix p a) (k : Prefix q a) :
    Prefix p q ∨ Prefix q p :=
  (Nat.le_total p.length q.length).imp (h.linear k) (k.linear h)

theorem straddles_nest (p0 : Short p a) (e : Straddles a b) :
    Prefix p b ∨ Prefix b p := by
  rcases e with e|e
  · exact p0.1.either e
  · exact .inl ((p0.1.shorter p0.2).trans e)

variable (L : LocalLaw)
include L

theorem Move.decreases (v : InTree a) (e : Move b a) : Less b a :=
  e.elim (fun t => (L v t).1) (fun p => p.1.less p.2)

theorem Reach.decreases (v : InTree a) (h : Reach a b) : a = b ∨ Less b a := by
  induction h with
  | here => exact .inl rfl
  | more e _ ih =>
    have z := e.decreases L v
    rcases ih (v.down e) with rfl|t
    · exact .inr z
    · exact .inr (t.trans z)

theorem children (v : InTree a) (e : Move b a) (f : Move c a) :
    Prefix b c ∨ Prefix c b := by
  rcases e with ⟨n,e⟩|p <;> rcases f with ⟨m,f⟩|q
  · exact (Nat.le_total n m).imp (e.nested f) (f.nested e)
  · exact (straddles_nest q (L v ⟨_,e⟩).2).symm
  · exact straddles_nest p (L v ⟨_,f⟩).2
  · exact p.1.either q.1

/-- Count a path with padding. In the fork argument we remove two edges
and add at most one edge, so no global termination is needed. -/
inductive Route : Nat → Graph → Graph → Prop
  | stay (n a) : Route n a a
  | step {n : Nat} {a b c} : Move b a → Route n b c → Route (n+1) a c

omit L in
theorem Reach.route (p : Reach a b) : ∃ n, Route n a b := by
  induction p with
  | here => exact ⟨0,.stay _ _⟩
  | more e _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,.step e h⟩

omit L in
theorem Route.reach {n : Nat} (p : Route n a b) : Reach a b := by
  induction p with
  | stay => exact .here _
  | step e _ ih => exact .more e ih

omit L in
theorem Route.pad {n : Nat} (p : Route n a b) : Route (n+1) a b := by
  induction p with
  | stay => exact .stay _ _
  | step e _ ih => exact .step e ih

omit L in
theorem Route.back {n : Nat} (p : Route n a b) (f : Prefix a c)
    (h : canon c = c) : Route (n+1) c b := by
  rcases Nat.eq_or_lt_of_le f.len with e|l
  · obtain rfl := f.eq e h
    exact p.pad
  exact .step (.inr ⟨f,l⟩) p

theorem Route.fork {a b c : Graph} {n m : Nat} (v : InTree a) (s : Route n a b) (t : Route m a c) :
    Reach b c ∨ Reach c b := by
  cases s with
  | stay => exact .inl t.reach
  | step e u =>
    cases t with
    | stay => exact .inr (.more e u.reach)
    | step f w =>
      rcases children L v e f with p|p
      · exact Route.fork (v.down f) (u.back p f.canon) w
      · exact Route.fork (v.down e) u (w.back p e.canon)
termination_by n+m
decreasing_by all_goals omega

theorem descendants (v : InTree a) (s : Reach a b) (t : Reach a c) :
    Reach b c ∨ Reach c b := by
  obtain ⟨n,u⟩ := s.route
  obtain ⟨m,w⟩ := t.route
  exact Route.fork L v u w

def AllSeeds : Prop := ∀ n, Acc Move (start n)

theorem tree_comparable (p0 : InTree a) (q0 : InTree b) : Reach a b ∨ Reach b a := by
  obtain ⟨n,h⟩ := p0
  obtain ⟨m,g⟩ := q0
  let k := max n m
  have e := (start_prefix (Nat.le_max_left n m)).reachable (canon_start k)
  have f := (start_prefix (Nat.le_max_right n m)).reachable (canon_start k)
  exact descendants L ⟨k,.here _⟩ (e.trans h) (f.trans g)

theorem earlier_reachable (u : InTree a) (v : InTree b) (h : Less b a) : Reach a b := by
  rcases tree_comparable L u v with p|p
  · exact p
  rcases p.decreases L v with rfl|g
  · exact False.elim (Less.irrefl _ h)
  exact False.elim (h.asymm g)

theorem path_total (a b : Term) : prior a b ∨ a = b ∨ prior b a := by
  have u := a.property.tree
  have v := b.property.tree
  rcases tree_comparable L u v with p|p
  · rcases p.decreases L u with e|h
    · exact .inr (.inl (Subtype.ext e))
    · exact .inr (.inr h)
  · rcases p.decreases L v with e|h
    · exact .inr (.inl (Subtype.ext e.symm))
    · exact .inl h

theorem tree_acc (v : InTree a) (h : Acc Move a) :
    ∀ b : Term, Reach a b.val → Acc prior b := by
  induction h with
  | intro a _ ih =>
    intro b p
    cases p with
    | @more _ x _ e q => exact ih x e (v.down e) b q
    | here =>
      constructor
      intro c t
      have q := earlier_reachable L v c.property.tree t
      generalize hc : c.val = y at q
      cases q with
      | here =>
        change Less c.val b.val at t
        rw [hc] at t
        exact False.elim (Less.irrefl _ t)
      | @more _ x _ e r =>
        rw [← hc] at r
        exact ih x e (v.down e) c r

theorem standard_wellFounded (T : AllSeeds) : WellFounded prior := by
  constructor
  intro b
  obtain ⟨n,h⟩ := b.property.tree
  exact tree_acc L ⟨n,.here _⟩ (T n) b h
end
end BLBMS
