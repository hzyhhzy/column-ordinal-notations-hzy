import Direct

/-! Restoring the empty word and the external limit. Accessibility is
    proved at the limit, so also at every word in the generated domain.
    The relation below the limit permits *more* than the displayed FS. -/
namespace WBM

inductive Term where
  | zero
  | data : Tape → Term
  | top

def seed : Nat → Term
  | 0 => .zero
  | 1 => .data []
  | n+2 => .data (triangle (n+1) 1)

inductive Expand : Term → Term → Prop
  | start (n : Nat) : Expand (seed n) .top
  | endWord : Expand .zero (.data [])
  | replace {u v} (m : Move u v) : Expand (.data u) (.data v)

theorem zero_acc : Acc Expand .zero := by
  constructor
  intro y e
  cases e

theorem data_acc {v} (a : Acc Move v) : Acc Expand (.data v) := by
  induction a with
  | intro v _ ih =>
    constructor
    intro y e
    cases e with
    | endWord => exact zero_acc
    | replace h => exact ih _ h

theorem seed_acc (n : Nat) : Acc Expand (seed n) := by
  match n with
  | 0 => exact zero_acc
  | 1 => exact data_acc (moves_accessible 0 0)
  | n+2 => exact data_acc (moves_accessible (n+1) 1)

theorem top_acc : Acc Expand .top := by
  constructor
  intro y e
  cases e with
  | start n => exact seed_acc n

/-- Terms below the external limit. -/
def Domain := {a : Term // Relation.TransGen Expand a .top}
def Strict (b a : Domain) := Relation.TransGen Expand b.val a.val

theorem domain_wf : WellFounded Strict := by
  constructor
  intro a
  suffices ∀ b : Term, Acc (Relation.TransGen Expand) b →
      ∀ x : Domain, x.val=b → Acc Strict x from
    this _ (top_acc.transGen.inv a.property) a rfl
  intro b h
  induction h with
  | intro b _ ih =>
    intro x eq
    constructor
    intro y p
    apply ih _ _ y rfl
    change Relation.TransGen Expand _ b
    rw [←eq]; exact p

theorem no_infinite_descent (f : Nat → Term) (start : f 0=.top)
    (down : ∀ i, Relation.TransGen Expand (f (i+1)) (f i)) : False := by
  suffices ∀ t, Acc (Relation.TransGen Expand) t → ∀ i, f i=t → False from
    this _ top_acc.transGen 0 start
  intro t h
  induction h with
  | intro t _ ih =>
    intro i eq
    exact ih _ (eq ▸ down i) _ rfl

end WBM
