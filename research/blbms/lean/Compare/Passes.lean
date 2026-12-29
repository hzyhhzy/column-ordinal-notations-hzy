import Compare.Stack
/-! Cut tests in a left-to-right traversal and their stability below an extension of the visible stack. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


theorem LegalHeads.skip (h : LegalHeads D n F (U++V)) : LegalHeads D n (F++U) V := by
  induction U generalizing F with
  | nil => simpa using h
  | cons e Q ih =>
    rcases e with ⟨p,H⟩
    simpa using ih h.first.2.2

theorem LegalHeads.before (h : LegalHeads D n F (U++V)) : LegalHeads D n F U := by
  induction U generalizing F with
  | nil => exact .nil
  | cons e Q ih =>
    rcases e with ⟨p,H⟩
    exact .cons h.first.1 h.first.2.1 (ih h.first.2.2)

theorem LegalHeads.toward (h : LegalHeads D n [] (U++V)) : LegalHeads D n U V := by
  simpa using h.skip (U:=U) (V:=V)

theorem LegalHeads.sound (h : LegalHeads D n [] Q) : Sound D n Q := by
  rintro U p H V rfl
  exact h.toward.first.1

theorem Sound.before (h : Sound D n (Q++V)) : Sound D n Q := by
  rintro U p H F rfl
  exact h (H:=H) (V:=F++V) (by simp)

theorem Sound.prev_lt (h : Sound D n Q) (e : 0<n) : prev n Q<n := by
  induction Q using List.reverseRecOn with
  | nil => simp;omega
  | append_singleton Q a _ =>
    rcases a with ⟨p,H⟩
    rw [prev_last]
    exact (h (V:=[]) rfl).1

def Secure (D : Stack) (n : Nat) : Prop :=
  ∀ ⦃x⦄, x<n → Sound D x (D x).1 ∧ ∀ ⦃p⦄, (D x).2=some p → Pass D x (D x).1 p

theorem Secure.down (S : Secure D n) (l : m≤n) : Secure D m :=
  fun _ g => S (g.trans_le l)

theorem Secure.init : Secure ScanRead.init 0 := fun _ l => False.elim (Nat.not_lt_zero _ l)

theorem Secure.lower (S : Secure D n) (l : x<n) (e : Allows D W x p) : p<x := by
  rcases e with e|⟨U,H,V,e,_⟩
  · exact ((S l).2 e).1
  exact ((S l).1 e).1

theorem Way.le_of (P : Way D W x y) (S : Secure D n) (l : x<n) : y≤x := by
  induction P with
  | refl => exact le_rfl
  | step e _ ih =>
    have m := S.lower l e
    exact (ih (m.trans l)).trans m.le

theorem Way.same (P : Way D W x y) (S : Secure D n) (l : x<n)
    (u : ∀ i, i<n → D i=A i) : Way A W x y := by
  induction P with
  | refl => exact .refl
  | @step i j z e _ ih =>
    exact .step (by unfold Allows;rw [←u i l];exact e) (ih ((S.lower l e).trans l))

theorem Pass.same (P : Pass D x U p) (H : Sound D x U) (S : Secure D n)
    (l : x≤n) (u : ∀ i, i<x → D i=A i) : Pass A x U p :=
  ⟨P.1,P.2.same (S.down l) (H.prev_lt (Nat.zero_le p |>.trans_lt P.1)) u⟩

theorem Sound.same (h : Sound D x Q) (S : Secure D n) (l : x≤n)
    (u : ∀ i, i<x → D i=A i) : Sound A x Q := by
  rintro U p H V e
  have a := h e
  rw [e] at h
  exact a.same h.before S l u

theorem Secure.next (S : Secure D n) (h : Sound D n Q)
    (t : ∀ ⦃p⦄, o=some p → Pass D n Q p) : Secure (push D n Q o) (n+1) := by
  intro x l
  by_cases b : x=n
  · subst x
    rw [push_here]
    exact ⟨h.same S le_rfl fun _ m => (push_low m).symm,
      fun _ e => (t e).same h S le_rfl fun _ m => (push_low m).symm⟩
  have J : x<n := by omega
  rw [push_low J]
  exact ⟨(S J).1.same S J.le fun _ m => (push_low (m.trans J)).symm,
    fun _ e => ((S J).2 e).same (S J).1 S J.le fun _ m => (push_low (m.trans J)).symm⟩

theorem Secure.full (S : Secure D n) (h : Sound D n Q) :
    Secure (push D n Q none) (n+1) := S.next h (by simp)

theorem Secure.tip (S : Secure D n) (h : Sound D n Q) (g : Pass D n Q p) :
    Secure (push D n Q (some p)) (n+1) := S.next h (by intro r e;cases e;exact g)

end ScanRead
end BLBMS
