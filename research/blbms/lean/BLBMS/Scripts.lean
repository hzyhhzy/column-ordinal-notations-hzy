import BLBMS.Descent

/-! A total enumerator of the auxiliary tree. Codes may repeat a vertex.
Invalid instructions are skipped. The code order will break ties by the
natural order of the codes. -/
namespace BLBMS
set_option autoImplicit false

abbrev Instruction := Nat × Nat
abbrev Script := Nat × List Instruction

def perform (a : Graph) (p : Instruction) : Option Graph :=
  if p.1 = 0 then
    if p.2 < a.length then some (cut p.2 a) else none
  else if a.isEmpty || !readable (normalize a) (p.1-1) then none
  else evalFS p.2 a (p.1-1)

def advance (a : Graph) (p : Instruction) : Graph :=
  (perform a p).getD a

def run (s : Script) : Graph := s.2.foldl advance (start s.1)

variable {a b c : Graph} {p : Instruction}

theorem perform_short (a : Graph) (k : Nat) :
    perform a (0,k) = if k < a.length then some (cut k a) else none := by
  simp [perform]

theorem perform_succ {n fuel : Nat} :
    perform a (n+1,fuel) = some b ↔ Input a n ∧ evalFS fuel a n = some b := by
  simp only [perform, Nat.add_one_ne_zero, if_false,Nat.add_sub_cancel, Input]
  split
  · simp_all; grind
  · simp_all

theorem perform_iff : Move b a ↔ ∃ p, perform a p = some b := by
  constructor
  · rintro (⟨n,e⟩|⟨p,l⟩)
    · obtain ⟨u,k,v⟩ := Next.iff_eval.mp e
      exact ⟨(n+1,k),perform_succ.mpr ⟨u,v⟩⟩
    exact ⟨(0,b.length),by rw [perform_short,if_pos l,p.full]⟩
  rintro ⟨⟨_|n,k⟩,e⟩
  · rw [perform_short] at e
    split at e
    · cases e
      right
      exact ⟨⟨_,rfl⟩,by simp; omega⟩
    contradiction
  obtain ⟨u,v⟩ := perform_succ.mp e
  exact .inl ⟨n,Next.iff_eval.mpr ⟨u,k,v⟩⟩

theorem advance_reach (a : Graph) (p : Instruction) : Reach a (advance a p) := by
  unfold advance
  cases h : perform a p with
  | none => exact .here _
  | some z => exact .single (perform_iff.mpr ⟨p,h⟩)

theorem fold_reach (a : Graph) (l : List Instruction) :
    Reach a (l.foldl advance a) := by
  induction l generalizing a with
  | nil => exact .here _
  | cons p l ih => exact (advance_reach a p).trans (ih _)

theorem Reach.fold (h : Reach a b) :
    ∃ l : List Instruction, l.foldl advance a = b := by
  induction h with
  | here => exact ⟨[],rfl⟩
  | more e _ ih =>
    obtain ⟨p,t⟩ := perform_iff.mp e
    obtain ⟨l,k⟩ := ih
    exact ⟨p::l,by simp [advance,t,k]⟩

theorem run_tree (s : Script) : InTree (run s) := ⟨s.1,fold_reach _ _⟩

theorem run_iff : InTree a ↔ ∃ s, run s = a := by
  constructor
  · rintro ⟨n,p⟩
    obtain ⟨l,h⟩ := p.fold
    exact ⟨(n,l),h⟩
  rintro ⟨s,rfl⟩
  exact run_tree _

/-- Equality after forgetting the stars on any two reached states is
already equality of the stored matrices. -/
theorem key_faithful (h : InTree a) (v : InTree b) (e : key a = key b) : a = b := by
  have bad (t : Less a b) : False := by
    change List.Lex _ (key a) (key b) at t
    rw [e] at t
    exact Less.irrefl b t
  rcases tree_comparable localLaw h v with p|p
  · apply (p.decreases localLaw h).resolve_right
    intro t
    change List.Lex _ (key b) (key a) at t
    rw [e] at t
    exact Less.irrefl b t
  exact ((p.decreases localLaw v).resolve_right bad).symm

def Below (a b : Graph) := a = b ∨ Less a b

theorem Below.trans (h : Below a b) (k : Below b c) : Below a c := by
  rcases h with rfl|l
  · exact k
  rcases k with rfl|t
  · exact .inr l
  exact .inr (l.trans t)

theorem run_bounded (s : Script) : Below (run s) (start s.1) := by
  rcases (fold_reach (start s.1) s.2).decreases localLaw ⟨_,.here _⟩ with e|l
  · exact .inl e.symm
  exact .inr l

/-- The arithmetical covering property. Every earlier state is below
some single successful edge, including truncation edges. -/
theorem cover_child (h : InTree a) (v : InTree b) (l : Less b a) :
    ∃ p c, perform a p = some c ∧ Below b c := by
  cases earlier_reachable localLaw h v l with
  | here => exact (Less.irrefl _ l).elim
  | more m q =>
    obtain ⟨p,e⟩ := perform_iff.mp m
    exact ⟨_,_,e,(q.decreases localLaw (h.down m)).imp_left Eq.symm⟩

theorem earlier_state (h : InTree a) (v : InTree b) :
    Less a b ∨ a = b ∨ Less b a := by
  rcases key_trichotomy a b with l|p|l
  · exact .inl l
  · exact .inr (.inl (key_faithful h v p))
  exact .inr (.inr l)

theorem tree_induction (t : AllSeeds) (P : Graph → Prop)
    (s : ∀ x, InTree x → (∀ p y, perform x p = some y → P y) → P x)
    (h : InTree a) : P a := by
  have w : Acc Move a := by
    obtain ⟨n,k⟩ := h
    suffices ∀ {x y}, Reach x y → Acc Move x → Acc Move y from this k (t n)
    intro x y r
    induction r with
    | here => exact id
    | more p _ ih => exact fun u => ih (u.inv p)
  induction w with
  | intro u _ ih =>
    apply s _ h
    intro p y r
    have e := perform_iff.mpr ⟨p,r⟩
    exact ih _ e (h.down e)

end BLBMS
