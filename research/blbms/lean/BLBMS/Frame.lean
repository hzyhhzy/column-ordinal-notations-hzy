import BLBMS.Healthy
/-! A reading of a physical graph. Each visible column contributes
its beginning, the heads already passed, and (when closed) its end.
The end has the same vertex as the column, with a different tag. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l u v n : Nat}

inductive Event where
  | start (r : Nat)
  | slot (x : Nat)
  deriving Repr, DecidableEq, Inhabited

def Event.atV : Event → Nat
  | .start x | .slot x => x

def Event.base (a : Graph) : Event → Nat
  | .start x => x
  | .slot x => site a x

def Event.inside (a : Graph) : Event → Event → Prop
  | .start _, .slot _ => True
  | .slot x, .slot y => slotLt (site a x) x y
  | _, .start _ => False

def Event.lt (a : Graph) (x y : Event) :=
  x.base a < y.base a ∨ x.base a = y.base a ∧ inside a x y

structure Frame where
  a : Graph
  tip : Nat
  shut : Bool
  deriving Repr, DecidableEq, Inhabited

def ClearAt (a : Graph) (x : Nat) := ∀ z, Within a z x → ¬marked a z

structure Frame.Ok (p : Frame) : Prop where
  valid : Healthy p.a
  column : IsCol p.a p.tip
  final : past p.a p.tip = p.a.length
  clear : ClearAt p.a p.tip

namespace Frame
def On (p : Frame) (r : Nat) := r ∈ visible p.a p.tip ∨ r = p.tip
def Closed (p : Frame) (r : Nat) :=
  past p.a r ≤ p.tip ∨ r = p.tip ∧ p.shut = true
def Enter (p : Frame) (x : Nat) := Within p.a x p.tip
def Live (p : Frame) : Event → Prop
  | .start r => p.On r
  | .slot x => p.On (site p.a x) ∧ ((cell p.a x).column → p.Closed x) ∧ x < p.a.length

def Last (p : Frame) : Event → Prop
  | .start r => r=p.tip ∧ p.shut=false ∧ r+1=p.a.length
  | .slot x => (x=p.tip ∧ p.shut=true) ∨
    (x ∈ heads p.a p.tip ∧ p.shut=false ∧ past p.a x=p.a.length)

end Frame

variable {p q : Frame} {f g e : Event}
namespace Event

theorem base_le (a : Graph) (e : Event) : e.base a ≤ e.atV := by
  cases e
  · exact Nat.le_refl _
  exact site_le _ _

theorem lt.ne (m : lt a e f) : e ≠ f := by
  rintro rfl
  have l := m.resolve_left (Nat.lt_irrefl _)
  cases e
  · exact l.2
  exact slotLt.irrefl _ _ l.2

theorem lt.trans (m : lt a e f) (k : lt a f g) : lt a e g := by
  rcases m with m|⟨m,h⟩ <;> rcases k with k|⟨k,t⟩
  · exact .inl (Nat.lt_trans m k)
  · exact .inl (by omega)
  · exact .inl (by omega)
  refine .inr ⟨m.trans k,?_⟩
  cases f <;> cases g <;> cases e <;> simp only [inside,base] at h t k m ⊢ <;> try contradiction

  rw [← m] at t
  exact slotLt.trans h t

theorem trichotomy (a : Graph) (e f : Event) : lt a e f ∨ e=f ∨ lt a f e := by
  rcases Nat.lt_trichotomy (e.base a) (f.base a) with l|m|r
  · exact .inl (.inl l)
  · cases e <;> cases f
    · exact .inr (.inl (congrArg _ m))
    · exact .inl (.inr ⟨m,trivial⟩)
    · exact .inr (.inr (.inr ⟨m.symm,trivial⟩))
    rename_i x y
    rcases slot_trichotomy (site a x) x y with l|rfl|r
    · exact .inl (.inr ⟨m,l⟩)
    · exact .inr (.inl rfl)
    change site a x = site a y at m
    rw [m] at r
    exact .inr (.inr (.inr ⟨m.symm,r⟩))
  exact .inr (.inr (.inl r))

end Event

namespace Frame
theorem Ok.form (s : Ok p) : Form p.a := s.valid.1.toForm

theorem On.le (m : On p r) : r ≤ p.tip :=
  m.elim (fun h => Nat.le_of_lt (visible_mem.mp h).1) Nat.le_of_eq

theorem On.col (m : On p r) (s : Ok p) : IsCol p.a r := by
  rcases m with h|d
  · exact ⟨Nat.lt_trans (visible_mem.mp h).1 s.column.bound,(visible_mem.mp h).2.1⟩
  exact d.symm ▸ s.column

theorem On.prev (m : On p r) (v : t ∈ visible p.a r) : On p t :=
  .inl (m.elim (visible_trans v) fun l => l ▸ v)

theorem On.path (m : On p r) (l : r<t) (k : t ≤ p.tip) : r ∈ visible p.a t :=
  visible_back (m.resolve_right (by omega)) l k

theorem On.clear (m : On p r) (s : Ok p) : ClearAt p.a r := by
  intro z q
  apply s.clear
  rcases m with t|t
  · exact q.older t s.column.bound
  exact t ▸ q

theorem On.final (m : On p r) (s : Ok p) (u : p.tip < past p.a r) :
    past p.a r = p.a.length := by
  rcases m with t|rfl
  · have k : Within p.a r p.tip := ⟨(visible_mem.mp t).1,u⟩
    exact Nat.le_antisymm (past_le _ _) (s.final ▸ k.nested)
  exact s.final

theorem On.depth (n : On p t) (s : Ok p) (l : t ≤ x) (u : x < p.a.length) :
    (cell p.a t).depth ≤ (cell p.a x).depth := by
  rcases Nat.eq_or_lt_of_le l with rfl|k
  · exact Nat.le_refl _
  by_cases h : x ≤ p.tip
  · exact visible_depth (n.path k h)
  have a : Within p.a p.tip x := ⟨by omega,by rwa [s.final]⟩
  apply Nat.le_trans _ (Nat.le_of_lt a.depth)
  rcases n with b|rfl
  · exact visible_depth b
  exact Nat.le_refl _

theorem On.to_left (m : On p r) (s : Ok p) (l : r < t) (n : On p t) (v : x ∈ heads p.a r) :
    x < t := by
  apply Nat.lt_of_not_ge
  intro k
  have a : Within p.a r t := (head_within v).right l k
  have d := a.depth
  have f := (head_mem v).2.2
  have c := (n.col s).kind
  have e := (m.col s).kind
  simp only [Cell.column,beq_iff_eq] at c e
  have I := n.depth s k (head_within v).bound
  omega

end Frame
end BLBMS
