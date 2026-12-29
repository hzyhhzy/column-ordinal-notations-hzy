import Compare.Ribbon
/-! Split a replacement at a preceding column, an open head or the stopping column. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


open BTBMS.Closure

theorem stitch_side (r s : Nat) (B : Forest) (k : Nat) (Q : Column) (v : X≠[]) :
    replaceAt r s B k (.node (Q::X))=
      .node (Tree.mapCol (shiftVal r s) Q::(replaceAt r s B k (.node X)).cols) := by
  cases X with
  | nil => contradiction
  | cons G X =>
    cases k with
    | zero => simp [replaceAt,Tree.cols]
    | succ k => simp only [replaceAt,mapLast,Tree.cols]

theorem stitch_inner (r s : Nat) (B : Forest) (k : Nat) (U : Column) (p : Nat) (H : Forest) :
    replaceAt r s B (k+1) (.node [U++[(p,H)]])=
      .node [Tree.mapCol (shiftVal r s) U++[(shiftVal r s p,replaceAt r s B k H)]] := by
  simp only [replaceAt,mapLast]
  rw [mapLast_eq,Closure.mapCol_eq_map]
  simp

theorem stitch_stop (r s : Nat) (B : Forest) (Q : Column) :
    replaceAt r s B 0 (.node [Q])=B := by
  cases B
  simp [replaceAt,Tree.cols]

theorem Strip.ship {f σ : Nat → Nat} {l δ e : Nat}
    (D : Delivery a b l δ f σ) (v : ∀ ⦃x⦄, l≤x → f x=x+e)
    (C : IsCol a r) (m : ∀ ⦃x⦄, x∈heads a r → f x∈heads b t)
    (s : Strip a r n h U) (k : l≤n) : Strip b t (n+e) (h+e) (Tree.mapCol σ U) := by
  induction s with
  | nil => exact .nil
  | @cons n h x p H Q y u z g w _ ih =>
    have L := k.trans u
    rw [Tree.mapCol]
    refine .cons (m y) (by rw [v L];omega) (by rw [v L];omega)
      (D.gets L (C.head y) g) (D.body L (C.head y) w) ?_
    rw [v L,Nat.add_right_comm x e 1]
    exact ih (Nat.le.step L)

#print axioms Strip.ship

end ScanRead
end BLBMS
