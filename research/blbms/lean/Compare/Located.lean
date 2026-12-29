import Compare.Crossing
import Compare.Reduce
/-! Keep the occurrence and minimality information needed by the replacement argument, independently of later material on the stack. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}

def SameLow (D A : Stack) (n : Nat) := ∀ i, i<n → D i=A i

theorem SameLow.refl : SameLow D D n := fun _ _ => rfl
theorem SameLow.symm (h : SameLow D A n) : SameLow A D n := fun _ l => (h _ l).symm
theorem SameLow.trans {Z : Stack} (h : SameLow D A n) (u : SameLow A Z n) : SameLow D Z n :=
  fun _ l => (h _ l).trans (u _ l)

theorem SameLow.more (n : Nat) (D : Stack) (U : Column) (o : Option Nat) :
    SameLow D (push D n U o) n := fun _ l => (push_low l).symm

theorem SameLow.short (h : SameLow D A n) (l : x≤n) : SameLow D A x :=
  fun _ u => h _ (u.trans_le l)

/-- The source occurrence, and the fact that a strictly larger legal replacement cannot
    use a marked physical entry here. The stack D is the stack seen at this occurrence. -/
structure Fixed (a : Graph) (E : Forest) (D : Stack) (t : Nat) (U : Column) (p : Nat)
    (H : Forest) : Prop where
  col : IsCol a t
  safe : Secure D (height a t)
  chosen : Fits a t (lastIx a t U) p H (index a t U p H)
  origin : ∃ C V, C.num 0=height a t ∧ Align E C D ∧ E.colAt C=some (U++(p,H)::V)
  test : Pass D (height a t) U p
  closed : ∀ ⦃x J⦄, Fits a t (lastIx a t U) p J x → H<J →
    LegalCols (push D (height a t) U (some p)) (height a t+1) (some (height a t)) J.cols →
    ¬marked a x

def Located (a : Graph) (E : Forest) (D : Stack) (t : Nat) (U : Column) (p : Nat)
    (H : Forest) := ∃ A, SameLow D A (height a t) ∧ Fixed a E A t U p H

theorem Fixed.here (h : Fixed a E D t U p H) : Located a E D t U p H :=
  ⟨D,.refl,h⟩

theorem Located.change (h : Located a E D t U p H) (d : SameLow D A (height a t)) :
    Located a E A t U p H := by
  obtain ⟨G,l,z⟩ := h
  exact ⟨G,d.symm.trans l,z⟩

theorem Located.chosen (h : Located a E D t U p H) :
    Fits a t (lastIx a t U) p H (index a t U p H) := by
  obtain ⟨_,_,f⟩ := h;exact f.chosen

theorem fixed_at (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (P : RowFocus a Z R t U k) (s : Site E Z R ((U++(p,H)::V)::X) D o)
    (g : height a t=(Z.pt R).num 0)
    (y : Fits a t (lastIx a t U) p H (index a t U p H)) : Fixed a E D t U p H := by
  have h := s.good.first.2.1
  refine ⟨P.col,g.symm ▸ s.safe,y,⟨Z.pt R,V,g.symm,s.stack,s.origin.expose⟩,
    by rw [g];exact h.toward.first.1,?_⟩
  intro x J u b v
  have r : Legal (rowOut Z R U [(p,J)]) := by
    rw [g] at v
    exact s.publish (Y:=[U++[(p,J)]]) (.cons s.good.first.1.swap
      (h.before.put (.cons h.toward.first.1 v .nil)) .nil)
  have z : E < rowOut Z R U [(p,J)] := by
    apply s.increasing (Y:=[U++[(p,J)]])
    cases H;cases J
    exact ((plt_of_lt b).child U V [] p).higher X []
  have q := M.pin (H:=rowOut Z R U [(p,J)]) ⟨r,(l.trans z).le⟩
  have k := P.pin (V:=[(p,J)]) (.cons u.mem u.later u.addr u.body .nil) q
  exact k.clear M.toHolder (M.toHolder.retrieve F.all) M.openEnd P.col
    u.mem u.later (P.bound u.mem u.later) u.addr u.body

end ScanRead
end BLBMS
