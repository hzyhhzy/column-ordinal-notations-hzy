import DeltaParse

/- Adapted from the user’s ZW-r Lean proof, Order.lean. -/

namespace ZWDelta

abbrev Lex := List.Lex (fun a b : Nat => a<b)
def Earlier (s : Feed) (a b : Word) := Reads s a ∧ Lex (digits a) (digits b)
def Ordered (s : Feed) := ∀ a, Reads s a → Acc (Earlier s) a
def Safe (X : Col) := 1<X.h → Ordered (supply X)

variable {s : Feed} {a b : Word} {X Y : Col}

theorem first_cases (r : Lex (digits (Y::b)) (digits (X::a))) :
    Y.h<X.h ∨ Y.h=X.h ∧ Lex (digits b) (digits a) := by
  suffices h : ∀ (y x : Nat) (b a : List Nat), Lex (y::b) (x::a) →
      y<x ∨ y=x ∧ Lex b a from h _ _ _ _ r
  intro y x b a w
  cases w with
  | rel h => exact Or.inl h
  | cons h => exact Or.inr ⟨rfl,h⟩

theorem nil_acc (s) : Acc (Earlier s) [] := by
  constructor
  intro y h
  have l := h.2
  cases y <;> cases l

theorem lower_closed (big : 1<(s 0).h)
    (sub : Reads (supply (s 0)) a) (e : Earlier s b a) :
    Reads (supply (s 0)) b := by
  obtain ⟨q,r⟩ := e
  cases b with
  | nil => exact .stop
  | cons Y b =>
    cases a with
    | nil => cases r
    | cons X a =>
      have c := sub.head
      have u := supply_lt big
      have l := first_cases r
      exact (q.lt (by omega)).2

theorem lower_acc (big : 1<(s 0).h)
    (sub : Reads (supply (s 0)) a) (aok : Acc (Earlier (supply (s 0))) a) :
    Acc (Earlier s) a := by
  induction aok with
  | intro x _ ih =>
    constructor
    intro y e
    have t := lower_closed big sub e
    exact ih _ ⟨t,e.2⟩ t

theorem head_acc (h : Safe (s 0)) (t : Acc (Earlier (shift s)) a) :
    Acc (Earlier s) (s 0::a) := by
  induction t with
  | intro x _ ih =>
    constructor
    rintro (_|⟨y,ys⟩) ⟨valid,earlier⟩
    · exact nil_acc _
    rcases first_cases earlier with lt|⟨eq,tail⟩
    · obtain ⟨high,sub⟩ := valid.lt lt
      exact lower_acc high sub (h high _ sub)
    · obtain ⟨rfl,rest⟩ := valid.eq eq
      exact ih _ ⟨rest,tail⟩

theorem feed_order (good : ∀ j, Safe (s j)) : Ordered s := by
  intro x valid
  induction valid with
  | stop => exact nil_acc _
  | next _ ih => exact head_acc (good 0) (ih (fun j => good (j+1)))
  | down big sub _ => exact lower_acc big sub (good 0 big _ sub)

theorem safe_of_acc (acc : Acc Child X) : Safe X := by
  induction acc with
  | intro x _ ih =>
    intro big
    exact feed_order (fun j => ih _ (child_supply big j))

theorem top_order : Ordered top :=
  feed_order (fun j => safe_of_acc (good_top j))

def InDomain (ds : List Nat) : Prop := ∃ w, Standard w ∧ digits w=ds
abbrev Term := {ds : List Nat // InDomain ds}
def Less (x y : Term) := Lex x.val y.val

theorem lift_digits (st : Standard a) (acc : Acc (Earlier top) a) :
    Acc Less (⟨digits a, a,st,rfl⟩ : Term) := by
  induction acc with
  | intro x _ ih =>
    constructor
    rintro ⟨v,y,q,rfl⟩ small
    exact ih y ⟨q.reads,small⟩ q

/-- Strict well-foundedness is on bare digit lists from the actual
finite-iteration domain. There are no extra assumptions about terms. -/
theorem wellFounded : WellFounded Less := by
  constructor
  rintro ⟨v,y,q,rfl⟩
  exact lift_digits q (top_order y q.reads)

theorem no_infinite_chain (x : Nat → Term) (h : ∀ i, Less (x (i+1)) (x i)) :
    False := by
  suffices impossible : ∀ t, Acc Less t → ∀ i, x i=t → False by
    exact impossible (x 0) (wellFounded.apply _) 0 rfl
  intro t at'
  induction at' with
  | intro t _ ih =>
    rintro i rfl
    exact ih _ (h i) _ rfl

end ZWDelta
