import Compare.Ledger
/-! Local data at one selected head, including the already proved bound for its immediate predecessor. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


structure Current (a : Graph) (E : Forest) (D : Stack) (t : Nat) (U : Column) (p : Nat)
    (H : Forest) : Prop extends Bank a E D t where
  active : Located a E D t U p H
  previous : OnTime a D t U

namespace Current
variable (C : Current a E D t U p H)
include C

theorem test : Pass D (height a t) U p := C.active.ambient C.legal

theorem picked : Fits a t (lastIx a t U) p H (index a t U p H) := C.active.chosen

theorem old (v : r∈visible a t)
    (h : Way D (mass (height a t) (U++[(p,H)])) p (height a r)) :
    Paid a D t U r :=
  C.previous (C.active.cut_lt C.legal) v (C.test.2.join (h.lower mass_step.le))

theorem entry (v : r∈visible a t) (z : (D (height a r)).1=V++(q,J)::F) :
    Located a E D r V q J := ((C.row v).each z).1

theorem earlier_index (v : r∈visible a t)
    (z : (D (height a r)).1=V++(q,J)::F)
    (h : V=Q++[(s,B)]) : index a r Q s B < index a r V q J := by
  have j := (C.entry v z).chosen.later
  subst V
  rwa [lastIx_snoc] at j

theorem partner (v : r∈visible a t)
    (z : (D (height a r)).1=(Q++[(s,B)])++(q,J)::F)
    (b : x∈heads a t) (f : Ray a x r (index a r (Q++[(s,B)]) q J) true) :
    ∃ i, i∈heads a t ∧ i<x ∧ Ray a i r (index a r Q s B) true := by
  have k := C.earlier_index (Q:=Q) (s:=s) (B:=B) v z rfl
  rw [List.append_assoc,List.singleton_append] at z
  have G := (C.entry v z).chosen.mem
  have e := C.ok.2.bridge (C.col.head b) ⟨((show Seen a t (height a r) r from ⟨v,rfl⟩).col C.col),.inr G⟩
    f ⟨(head_mem G).1.ne',.inr k⟩
  dsimp only at e
  rw [owner_equal b] at e
  exact ⟨_,e⟩
end Current

end ScanRead
end BLBMS
