import BLBMS.Reopen
/-! The visible stack immediately before a column starts. There
are only two possibilities, even after a change of prefix. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

theorem level_node (s : inScope a) {y : Nat} (m : y < a.length)
    (l : n ≤ (cell a y).depth) :
    ∃ r, r ≤ y ∧ y < past a r ∧ (cell a r).depth=n := by
  rcases Nat.eq_or_lt_of_le l with k|k
  · exact ⟨y,Nat.le_refl _,past_gt m,k.symm⟩
  have d : (cell a y).depth ≠ 0 := by omega
  have t := owner_within s m d
  have w := (scope_at s m).1.resolve_left d
  obtain ⟨r,h,u,v⟩ := level_node s (Nat.lt_trans t.1 m)
    (by omega : n ≤ (cell a (owner a y)).depth)
  refine ⟨_,Nat.le_trans h (Nat.le_of_lt t.1),?_,v⟩
  rcases Nat.eq_or_lt_of_le h with rfl|g
  · exact t.2
  exact ((show Within a r (owner a y) from ⟨g,u⟩).trans t).2
termination_by y
decreasing_by exact t.1

namespace Frame
def NextTo (p : Frame) (r : Nat) :=
  r ∈ visible p.a p.tip ∧ ∀ k, k ∈ visible p.a p.tip → k ≤ r

inductive Gate (p : Frame) : Nat → Prop
  | side {r : Nat} (row : IsCol p.a r) (fin : past p.a r=p.tip)
    (height : (cell p.a r).depth=(cell p.a p.tip).depth) : Gate p r
  | down {x : Nat} (head : IsHead p.a x) (follow : x+1=p.tip)
    (outer : owner p.a p.tip=x) (inner : (cell p.a p.tip).depth ≠ 0) : Gate p x

theorem Ok.gate (s : Ok p) (m : 0 < p.tip) : ∃ r, p.Gate r := by
  obtain ⟨y,v⟩ : ∃ y, y+1=p.tip := ⟨p.tip-1,by omega⟩
  have yb := Nat.lt_trans (show y<p.tip by omega) s.column.bound
  rcases Nat.lt_or_ge (cell p.a y).depth (cell p.a p.tip).depth with k|k
  · have t := owner_is (by omega : y<p.tip) k (fun _ a b => by omega)
    have f := special_outer s.form s.column (by omega)
    exact ⟨y,.down (t ▸ f) v t (by omega)⟩
  obtain ⟨r,u,j,e⟩ := level_node s.form.scope yb k
  have z : r<p.tip := by omega
  have l := past_min z s.column.bound (Nat.le_of_eq e.symm)
  exact ⟨r,.side ⟨Nat.lt_trans z s.column.bound,by rw [Cell.column,e]; exact s.column.kind⟩
    (by omega) e⟩

theorem Gate.side_next (_s : Ok p) (b : IsCol p.a r) (m : past p.a r=p.tip)
    (h : (cell p.a r).depth=(cell p.a p.tip).depth) : p.NextTo r := by
  have l : r<p.tip := m ▸ past_gt b.bound
  constructor
  · refine visible_mem.mpr ⟨l,b.kind,?_⟩
    intro i t j
    rcases Nat.eq_or_lt_of_le j with rfl|q
    · exact Nat.le_of_eq h
    exact Nat.le_of_lt (past_gap t (m.symm ▸ q))
  intro k z
  apply Nat.le_of_not_gt
  intro u
  have t := past_gap u (m.symm ▸ (visible_mem.mp z).1)
  have w := visible_depth z
  omega

theorem Gate.down_next (s : Ok p) (b : IsHead p.a x) (l : x+1=p.tip)
    (h : owner p.a p.tip=x) (n : (cell p.a p.tip).depth ≠ 0) :
    p.NextTo (owner p.a x) := by
  have a := owner_within s.form.scope s.column.bound n
  rw [h] at a
  have v := (b.attached s.form.scope).trans a
  constructor
  · exact visible_mem.mpr ⟨v.1,(b.ownerCol s.form.scope).kind,
      fun _ j k => Nat.le_of_lt (v.right j k).depth⟩
  intro k z
  have o : p.On k := .inl z
  have R : p.On (owner p.a x) := (Enter.visible a s b).own b
  exact Nat.le_of_not_gt fun e => by
    have := R.to_left s e o (b.at_owner s.form.scope)
    have := (visible_mem.mp z).1
    omega

theorem Gate.next (u : p.Gate r) (s : p.Ok) : p.NextTo (site p.a r) := by
  cases u with
  | side a b c => rw [a.site_eq]; exact side_next s a b c
  | down a b c d => rw [a.site_eq]; exact down_next s a b c d

end Frame
end BLBMS
