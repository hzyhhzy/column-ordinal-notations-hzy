import Compare.Advance
/-! Full cursor bound along every path. The proof strengthens each visited position to the forward and backward assertions at the same time. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


namespace Current
variable (C : Current a E D t U p H)
include C

theorem travel (h : Relation.ReflTransGen (Hit D (mass (height a t) (U++[(p,H)]))) p n) :
    Way D (mass (height a t) (U++[(p,H)])) p n ∧
    ∃ c, Seen a t n c ∧ Transit a D t U p H c ∧ Paid a D t (U++[(p,H)]) c := by
  induction h with
  | refl =>
    obtain ⟨c,g⟩ := seen_of_lt C.test.1
    have tr := C.begin_at g
    exact ⟨.refl,c,g,tr,C.balance g.1 (by rw [g.2];exact .refl) tr⟩
  | @tail n m _ h ih =>
    obtain ⟨w,c,v,g,l⟩ := ih
    have k := w.join (.one h.allows)
    obtain ⟨d,u⟩ := seen_of_lt (k.end_lt C.safe C.test.1)
    have b := C.advance v.1 u.1 (by rw [v.2,u.2];exact h) l g
    exact ⟨k,d,u,b,C.balance u.1 (by rwa [u.2]) b⟩

theorem time : OnTime a D t (U++[(p,H)]) := by
  intro _ r v h
  rw [prev_last] at h
  obtain ⟨_,c,b,_,z⟩ := C.travel (h.exactPath C.safe C.test.1)
  have l := b.same (s:=r) ⟨v,rfl⟩
  rwa [l] at z
end Current

theorem Bank.record (h : Bank a E D t) (s : Record a E D t U)
    (w : Located a E D t U p H) : Record a E D t (U++[(p,H)]) :=
  s.add w (Current.time ⟨h,w,s.total⟩)

#print axioms Bank.record

end ScanRead
end BLBMS
