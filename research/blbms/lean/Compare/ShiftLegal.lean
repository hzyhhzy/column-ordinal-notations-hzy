import Compare.Detour
import Compare.StarLift
/-! The shifted body can replace an entry at a new host while preserving every active test. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {e : EntryAddr}

theorem Resident.install (g : InL E) (a : Align E C D) (e : E.colAt C=some (U++(p,H)::V))
    (b : Resident D A (C.num 0) U p H) (l : C.num 0<t)
    (S : Secure A t) (q : s<t) (v : Leads A s (C.num 0) (key (C.num 0) H)) (Q : Column) :
    LegalCols (push A t Q (some s)) (t+1) (some t) (reparent (C.num 0) t H).cols := by
  let r := C.num 0
  suffices ∀ d, t=r+d →
      LegalCols (push A t Q (some s)) (t+1) (some t) (Tree.mapCols (shiftVal r d) H.cols) by
    rw [reparent,map_cols]
    exact this _ (Nat.add_sub_of_le l.le).symm
  intro d u
  subst t
  let i : EntryAddr := ⟨C,U.length⟩
  have h := at_entry e
  have m : i∈E.entryAddrs := (Tree.mem_entryAddrs_iff E i).2 (by rw [show E.entryAt i=_ from h];rfl)
  have c : i.Contains (inside C U.length) := List.prefix_refl _
  have z : cap E i=[key r H] := by
    unfold cap Tree.heightAt
    rw [show E.entryAt i=_ from h];rfl
  have R := b.emulates l S q v Q
  have k := raise_cols g m c (a.child e) (child_suffix e) (d:=d)
    (A:=push A (r+d) Q (some s)) (by rw [inside_num,z];exact R) le_rfl (child_begins g.2.1 e)
  rw [inside_num,Nat.add_right_comm] at k
  exact k

#print axioms Resident.install

end ScanRead
end BLBMS
