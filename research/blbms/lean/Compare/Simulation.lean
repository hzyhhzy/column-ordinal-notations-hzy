import Compare.OrdinaryCopies
/-! Ordinary BTBMS steps are readable in smaller BLBMS holders. The transfer uses the raw pending graph followed by the actual completion. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


theorem simulate (F : BasicFacts) : Simulation := by
  intro a B E M l y g k n J p r
  obtain ⟨sd,e⟩ := Option.isSome_iff_exists.mp (stopData_of_stepKind k (by decide))
  obtain ⟨rd,h⟩ := Option.isSome_iff_exists.mp (rootData_of_ordinary k)
  have ne : E≠Tree.empty := by
    intro m
    rw [m] at e
    simp [stopData,stopDataBody,stopF,Tree.empty,stopCols] at e
  rw [expand_eq_paperOp ne g.1 g.2.1, paperOp_ordinary k e h] at r
  split at r
  · contradiction
  rename_i u
  cases r
  have w : rd.owner=true → remainder E rd≠[] := by
    intro b c
    apply u
    unfold remainder at c
    simp [c,b,show n≠0 by omega]
  obtain ⟨z,A⟩ := ordinary_copies (n:=n) F M l y g e h w
  obtain ⟨b,G,q,d⟩ := A.auxiliary M.toHolder rfl F.all n
  exact ⟨b,q,built_picks d ((Nat.zero_le _).trans_lt A.tv) z⟩

theorem reads_threshold (F : BasicFacts) (g : IsStd B) (M : LeastRead a (Candidate B)) :
    Picks a B := by
  obtain ⟨E,s,h⟩ := M.found
  exact (unique_at_minimum F (simulate F) g M s h).symm ▸ h

#print axioms simulate
#print axioms reads_threshold

end ScanRead
end BLBMS
