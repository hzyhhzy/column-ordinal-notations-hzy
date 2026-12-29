import Compare.Incident
/-! Advance to the next physical column along an actual scan response, preserving the simultaneous path bounds. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


variable {c : Nat}
namespace Current
variable (C : Current a E D t U p H)
include C

theorem move (v : c∈visible a t)
    (hit : Hit D (mass (height a t) (U++[(p,H)])) (height a c) q)
    (prior : Paid a D t (U++[(p,H)]) c)
    (r' : r∈visible a c) (g : (D (height a r)).1=Q++(s,B)::G)
    (m : x∈heads a t) (k : x ≤ index a t U p H) (l : height a r≤q)
    (j : y∈heads a c) (h : Ray a x c y true)
    (w : Ray a y r (index a r Q s B) true) :
    ∃ z, z∈heads a c ∧ y<z ∧ Decodes a z q ∧
      (Leads D q (height a r) (key (height a r) B) →
        Leads D (height a c) (height a r) (key (height a r) B)) := by
  obtain ⟨V,low,e⟩ := hit
  rcases e with t'|⟨J,F,z,high⟩
  · have e : (D (height a c)).2=some q := by rw [t']
    obtain ⟨u,b,a',d⟩ := C.tip v e
    exact ⟨u,b,C.before_tip v b a' m h j,d,fun P _ f b => .step (.inl e) (P f b)⟩
  have b := C.before_response v z prior high m k h
  have v' := (C.entry v z).chosen
  refine ⟨_,v'.mem,b,v'.addr,?_⟩
  intro Z W i lt
  refine .step (.inr ⟨V,J,F,z,?_⟩) (Z i lt)
  rcases lt_or_ge (mass (height a t) (U++[(p,H)])) [key (height a r) B] with a'|a'
  · have q' := C.advance_live v z r' g j b w l (low.trans_lt a') Z
    have v'' : [key (height a r) B] ≤ [key (height a c) J] := by
      rcases lt_or_eq_of_le q' with y|y
      · exact le_of_lt (List.cons_lt_cons_iff.2 (.inl y))
      rw [y]
    exact (lt.trans_le v'').trans_le letter_le
  exact (lt.trans_le a').trans high

theorem advance (v : c∈visible a t) (u : d∈visible a t)
    (hit : Hit D (mass (height a t) (U++[(p,H)])) (height a c) (height a d))
    (prior : Paid a D t (U++[(p,H)]) c) (P : Transit a D t U p H c) :
    Transit a D t U p H d := by
  intro r z l Q s B G g x m f k e
  have low : height a d<height a c := C.safe.lower (visible_lt v) hit.allows
  obtain ⟨y,j,h,w,T⟩ := P z (l.trans low.le) g m f k e
  have C' : Seen a t (height a c) c := ⟨v,rfl⟩
  have R := (show Seen a t (height a r) r from ⟨z,rfl⟩).restrict C' (l.trans_lt low)
  have D' := (show Seen a t (height a d) d from ⟨u,rfl⟩).restrict C' low
  obtain ⟨n,a',b,v',L⟩ := C.move v hit prior R.1 g m k l j h w
  obtain ⟨i,j',e',f'⟩ := split_star C.ok.1.toCoherent (C'.col C.col) D' R l j a' b.le v' w
  exact ⟨i,j',h.thenRay e',f',fun q => T (L q)⟩

end Current

end ScanRead
end BLBMS
