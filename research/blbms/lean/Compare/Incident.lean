import Compare.Transit
/-! At a responding column whose bound holds, the physical endpoint is strictly before the response, including in the active case. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


variable {c : Nat}

theorem passed (S : Healthy a) (e : IsCol a t) (d : IsCol a c)
    (b : x∈heads a t) (m : j∈heads a c) (l : j≤y) (f : Ray a x c y true) :
    ∃ z, z∈heads a t ∧ z≤x ∧ Ray a z c j true := by
  rcases lt_or_eq_of_le l with u|rfl
  · have g := S.2.bridge (e.head b) ⟨d,.inr m⟩ f ⟨(head_mem m).1.ne',.inr u⟩
    dsimp only at g
    rw [owner_equal b] at g
    exact ⟨_,g.1,g.2.1.le,g.2.2⟩
  exact ⟨x,b,le_rfl,f⟩

namespace Current
variable (C : Current a E D t U p H)
include C

theorem before_response (v : c∈visible a t) (z : (D (height a c)).1=V++(q,J)::F)
    (f : Paid a D t (U++[(p,H)]) c)
    (high : mass (height a t) (U++[(p,H)])<mass (height a c) (V++[(q,J)]))
    (m : x∈heads a t) (l : x ≤ index a t U p H) (w : Ray a x c y true) :
    y < index a c V q J := by
  by_contra! u
  have L := (C.entry v z).chosen.mem
  have Y := (show Seen a t (height a c) c from ⟨v,rfl⟩).col C.col
  obtain ⟨b,M,B,W⟩ := passed C.ok C.col Y m L u w
  exact high.not_ge (f z M (by rw [lastIx_snoc];exact B.trans l) W)

theorem before_tip (v : c∈visible a t) (k : z∈heads a c) (h : t<past a z)
    (m : x∈heads a t) (w : Ray a x c y true) (j : y∈heads a c) : y<z := by
  have l := star_before C.ok.1.toForm C.col (p:=height a c) ⟨v,rfl⟩ m w
  rcases lt_trichotomy z y with u|u|u
  · have r := past_earlier_head k j u
    have g := past_gt (head_within j).bound
    omega
  · subst z;omega
  exact u

theorem advance_live (v : c∈visible a t) (z : (D (height a c)).1=V++(q,J)::F)
    (r' : r∈visible a c) (g : (D (height a r)).1=Q++(s,B)::G)
    (u : y∈heads a c) (h : y < index a c V q J)
    (w : Ray a y r (index a r Q s B) true) (l : height a r≤q)
    (low : mass (height a c) V < [key (height a r) B])
    (b : Leads D q (height a r) (key (height a r) B)) :
    key (height a r) B ≤ key (height a c) J := by
  obtain ⟨N,T⟩ := (C.row v).each z
  have A := C.entry (visible_trans r' v) g
  have i : lastIx a c V<y := by
    by_contra! m
    have j := (N.ambient C.legal).2.join (b finite_mass low)
    have f := T (N.cut_lt C.legal) r' j g u m w
    exact low.not_ge (letter_le.trans f)
  exact (N.replace C.legal C.ok A g r' l u i h.le w b).1
end Current

end ScanRead
end BLBMS
