import Compare.Landing
/-! Relate the actual unmarked scan of the ordinary operation to the endpoint budget in the extended-key ledger. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


def sourceKeys (n : Nat) (Q : Column) := Q.map (fun e => relKey n e.2)
def stopAt (p : Nat) (G : Column) (s : Nat) (Q : Column) :=
  cursor (sourceKeys p G) (sourceKeys s Q)

theorem stop_eq : stopAt p G s Q=cursor (keys p G) (mass s Q) := by
  have m : StrictMono (fun x : Key => (x : WithTop Key)) := fun _ _ l => WithTop.coe_lt_coe.mpr l
  rw [mass,cursor_nu,stopAt,←cursor_map m]
  simp [keys,key,sourceKeys,Function.comp_def]

theorem stop_unpaid (z : stopAt p (U++(q,H)::V) s Q=U.length) :
    mass s Q < mass p (U++[(q,H)]) := by
  rw [stop_eq] at z
  have b := (cursor_spec (keys p (U++(q,H)::V)) (mass s Q) mass_sorted).2 (by rw [z];simp)
  rw [z,←mass_cut,List.take_append,Nat.add_sub_cancel_left,List.take_of_length_le (by omega)] at b
  exact b

theorem Landing.retains (u : Landing a E D t Q p)
    (g : (D p).1=U++(q,H)::F)
    (z : stopAt p (U++(q,H)::V) (height a t) Q=U.length) :
    (ordinaryData a).q ≤ index a (ordinaryData a).r U q H :=
  le_of_not_gt fun l => (not_le.mpr (stop_unpaid z)) (u.budget g l)

theorem Landing.active (u : Landing a E D t Q p)
    (m : x∈heads a (ordinaryData a).r) (l : t<past a x) :
    (ordinaryData a).q ≤ x := by
  have r := u.base.toReady
  rcases r.alts with ⟨_,e,h⟩|⟨_,_,w,h⟩
  · have k := (head_mem m).2.1
    change x+1≤past a (ordinaryData a).r at k
    rw [u.target,e] at h
    change past a (ordinaryData a).r≤t at h
    have := (show past a x≤past a (ordinaryData a).r from (head_within m).nested)
    omega
  rw [u.target] at h
  apply le_of_not_gt
  intro v
  have j := past_earlier_head m w v
  omega

#print axioms Landing.retains

end ScanRead
end BLBMS
