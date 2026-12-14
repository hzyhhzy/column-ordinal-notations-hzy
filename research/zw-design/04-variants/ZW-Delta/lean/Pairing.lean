import Growth
/-! Inversion at a cut and the two essential identities for transport. -/
namespace ZWr

structure Pairing (D N : Nat) (W : Tbl) (e : Wire) (i : Nat) : Prop extends Hit W e i where
  old : Shape D N 2 W
  source : Legal D N e.src
  arrows : Respect e.base W e.f
  terminal : e.base.grade i=2 → e.g=2 ∧ e.base.length=i+1
  oldprev : ∀ {x}, x<W.length → Legal D N (W.row x).src

variable {D N i x y : Nat} {W : Tbl} {e : Wire} {X : Col}
theorem pairing {p} (L : Legal D N X) (two : X.h=2) (lt : p<X.tab.length)
    (cut : (X.tab.row p).cut=some i) (eq : (X.tab.row p).f i=i) :
    Pairing D N X.tab (X.tab.row p) i := by
  have H := L.shape p lt
  exact ⟨locate L lt cut eq,by rw [← two];exact L.shape,L.prev lt,H.map,H.last i cut,fun {_} b => L.prev b⟩

/-- The reverse route on used coordinates. -/
def undo (e : Wire) (i z : Nat) :=
  if z<e.base.length then (if z<i then z else e.f z) else z-e.base.length

theorem inv_info (found : inverse e i x=some y) :
    y<e.base.length ∧ e.base.grade y<e.base.grade i ∧ e.f y=x := by
  have mem := List.mem_of_find?_eq_some found
  have test := List.find?_some found
  exact ⟨List.mem_range.mp mem, of_decide_eq_true test⟩

theorem move_early (e : Wire) {i x} (small : x<i) :
    move e i x=x := if_pos small

theorem Pairing.split (P : Pairing D N W e i) (x : Nat) :
    (x<i ∧ move e i x=x) ∨
    (∃ y, i≤y ∧ y<e.base.length ∧ e.base.grade y<e.base.grade i ∧
      e.f y=x ∧ move e i x=y) ∨ move e i x=e.base.length+x
    := by
  by_cases lt : x<i
  · exact .inl ⟨lt,move_early e lt⟩
  right
  cases h : inverse e i x with
  | none => right; simp [move,lt,h]
  | some y =>
    obtain ⟨vb,lo,eq⟩ := inv_info h
    by_cases yi : i≤y
    · exact .inl ⟨y,yi,vb,lo,eq,by simp [move,lt,h]⟩
    · have h' := P.fixes y (by omega) (Nat.le_of_lt lo)
      omega

namespace Pairing
variable (P : Pairing D N W e i)
include P

theorem shape : Shape D N e.g e.base := P.source.shape

theorem inv_low (y) (vy : y<e.base.length) (low : e.base.grade y<e.base.grade i) :
    inverse e i (e.f y)=some y := by
  cases atY : inverse e i (e.f y) with
  | none =>
    have h := List.find?_eq_none.mp atY y (List.mem_range.mpr vy)
    exact False.elim (h (by simp [low]))
  | some z =>
    obtain ⟨lt,_,eq⟩ := inv_info atY
    rw [P.arrows.inj _ lt _ vy eq]

theorem move_low (y) (vy : y<e.base.length) (low : e.base.grade y<e.base.grade i) :
    move e i (e.f y)=y := by
  by_cases lt : e.f y<i
  · have fixed : e.f (e.f y)=e.f y := by
      apply P.fixes _ lt
      rw [P.toHit.at_grade (Nat.le_of_lt lt),P.arrows.grade vy]
      omega
    have bound := P.left.1
    rw [move_early e lt,P.arrows.inj _ (by omega) _ vy fixed]
  · simp [move,lt,P.inv_low y vy low]

theorem move_le (x) : move e i x≤e.base.length+x := by
  rcases P.split x with h|⟨y,_,lt,_,_,eq⟩|eq <;> omega

theorem retract (x) : undo e i (move e i x) = x := by
  have lt := P.left.1
  rcases P.split x with ⟨s,eq⟩|⟨y,v,sz,_,he,eq⟩|eq
  · simp [eq,undo,s,show x<e.base.length by omega]
  · simp [eq,undo,sz,show ¬y<i by omega,he]
  · simp [eq,undo,Nat.not_lt_of_le (Nat.le_add_right _ _)]

theorem bottom_move (low : e.base.grade i=2) (xi : i≤x) :
    move e i x=e.base.length+x := by
  rcases P.split x with ⟨s,_⟩|⟨y,_,lt,lo,_⟩|eq
  · omega
  · have ge : 2 ≤ e.base.grade y := (P.shape _ lt).pos
    omega
  · exact eq

end Pairing
end ZWr
