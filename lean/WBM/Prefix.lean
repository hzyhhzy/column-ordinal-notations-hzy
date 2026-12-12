import Order

/-! The prefix argument for linearity. Each policy below chooses any
    prefix-ordered family of supported moves and permits deletion.
    It need not already be known to be deterministic or terminating. -/
namespace WBM

def Front (p a : Tape) := ∃ u : Tape, a=u++p

theorem Front.self (p : Tape) : Front p p := ⟨[],rfl⟩

theorem Front.trans {p a b} (h : Front p a) (k : Front a b) : Front p b := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨u,rfl⟩ := k
  exact ⟨u++v,(List.append_assoc ..).symm⟩

theorem Front.more {p a} (h : Front p a) (c : Cell) : Front p (c::a) :=
  h.trans ⟨[c],rfl⟩

theorem Write.keeps {x t w} (h : Write x t w) : Front t w := by
  induction h with
  | erase => exact .self _
  | append _ _ _ _ _ ih => exact ih.more _

theorem Move.left {v w} (m : Move v w) : Left v := by
  cases m.step with
  | replace _ ok _ => exact ok

theorem Move.keeps {x t w} (m : Move w (x::t)) : Front t w := by
  cases m.step with
  | replace wr _ _ => exact wr.keeps

inductive Path (R : Tape → Tape → Prop) : Tape → Tape → Prop
  | refl {a} : Path R a a
  | step {a b c} (edge : R b a) (tail : Path R c b) : Path R c a

variable {R : Tape → Tape → Prop}

structure Policy (R : Tape → Tape → Prop) : Prop where
  allowed : ∀ {a b}, R b a → Move b a
  cut : ∀ {x t}, Left (x::t) → R t (x::t)
  comparable : ∀ {a b c}, R b a → R c a → Front b c ∨ Front c b

theorem Path.join {a b c} (g : Path R c b) (f : Path R b a) : Path R c a := by
  induction f with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

theorem Policy.trim (f : Policy R) {p v} (h : Front p v) (ok : Left v) :
    Path R p v := by
  obtain ⟨u,rfl⟩ := h
  induction u with
  | nil => exact .refl
  | cons x u ih => exact .step (f.cut ok) (ih ok.1)

theorem Policy.cross (f : Policy R) {p v w} (s : Path R w v) (h : Front p v) :
    Front p w ∨ Path R w p := by
  induction s with
  | refl => exact .inl h
  | @step a b c e t ih =>
    obtain ⟨u,rfl⟩ := h
    cases u with
    | nil => exact .inr (.step e t)
    | cons x u =>
      exact ih ((show Front p (u++p) from ⟨u,rfl⟩).trans (f.allowed e).keeps)

theorem Policy.keeps_left (f : Policy R) {a b} (s : Path R b a) (ok : Left a) : Left b := by
  induction s with
  | refl => exact ok
  | step e _ ih => exact ih (f.allowed e).left

def TotalBelow (R : Tape → Tape → Prop) (a : Tape) :=
  ∀ {b c}, Path R b a → Path R c a → Path R b c ∨ Path R c b

theorem Policy.pair (f : Policy R) {p v b c} (small : TotalBelow R p)
    (h : Front p v) (ok : Left v) (x : Path R b p) (y : Path R c v) :
    Path R b c ∨ Path R c b := by
  rcases f.cross y h with keep|passed
  · exact .inl (x.join (f.trim keep (f.keeps_left y ok)))
  · exact small x passed

theorem Policy.total (f : Policy R) {a} (safe : Acc Move a) : TotalBelow R a := by
  induction safe with
  | intro a _ ih =>
    intro b c x y
    cases x with
    | refl => exact .inr y
    | step e x =>
      cases y with
      | refl => exact .inl (.step e x)
      | step g y =>
        rcases f.comparable e g with h|h
        · exact f.pair (ih _ (f.allowed e)) h (f.allowed g).left x y
        · exact Or.symm (f.pair (ih _ (f.allowed g)) h (f.allowed e).left y x)

def Generated (R : Tape → Tape → Prop) :=
  {w : Tape // ∃ d, Path R w (triangle (d+1) 1)}

def Before {R} (b a : Generated R) := Relation.TransGen R b.val a.val

theorem Policy.ordered (f : Policy R) : WellFounded (@Before R) := by
  constructor
  intro x
  obtain ⟨d,p⟩ := x.property
  have start : Acc R (triangle (d+1) 1) :=
    Subrelation.accessible (fun {_ _} e => f.allowed e) (moves_accessible (d+1) 1)
  have travel : ∀ {v w}, Path R w v → Acc R v → Acc R w := by
    intro v w h
    induction h with
    | refl => exact id
    | step e _ ih => exact fun a => ih (a.inv e)
  exact InvImage.accAux (r:=Relation.TransGen R) (fun b : Generated R => b.val)
    (travel p start).transGen x rfl

theorem Path.strict {a b} (p : Path R b a) : b=a ∨ Relation.TransGen R b a := by
  induction p with
  | refl => exact .inl rfl
  | step e _ ih =>
    right
    rcases ih with rfl|h
    · exact .single e
    · exact .tail h e

/-- Consecutive ordinary seeds are nested. This only uses the first
    seam of the higher seed. In particular they need not be prefixes. -/
def Nested (R : Tape → Tape → Prop) :=
  ∀ d, Path R (triangle (d+1) 1) (triangle (d+2) 1)

theorem Nested.lift {i j} (nest : Nested R) (le : i≤j) :
    Path R (triangle (i+1) 1) (triangle (j+1) 1) := by
  induction le with
  | refl => exact .refl
  | step le ih => exact ih.join (nest _)

theorem Policy.trichotomy (f : Policy R) (nest : Nested R) (a b : Generated R) :
    Before a b ∨ a=b ∨ Before b a := by
  obtain ⟨d,p⟩ := a.property
  obtain ⟨e,q⟩ := b.property
  have h := f.total (moves_accessible (max d e+1) 1)
    (p.join (nest.lift (Nat.le_max_left ..))) (q.join (nest.lift (Nat.le_max_right ..)))
  rcases h with x|x
  · rcases x.strict with eq|lt
    · exact .inr (.inl (Subtype.ext eq))
    · exact .inl lt
  · rcases x.strict with eq|lt
    · exact .inr (.inl (Subtype.ext eq.symm))
    · exact .inr (.inr lt)

end WBM
