import Compare.EndState
/-! Lift the reconstruction across a preceding column, choosing this column as root exactly when its address matches. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}
open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}
variable {sd : StopData} {rd : RootData}

theorem RouteRead.side (v : RouteRead a E sd rd (Z.pt (R++[Q])) (past a c) X
      (push D ((Z.pt R).num 0) Q none))
    (e : stopData E=some sd) (h : rootData E=some rd)
    (s : Site E Z R (Q::X) D o) (g : height a c=(Z.pt R).num 0)
    (C : IsCol a c) (w : PickHeads a c c Q)
    (d : (cell a (past a c)).depth=(cell a c).depth) :
    RouteRead a E sd rd (Z.pt R) c (Q::X) D := by
  rw [Branch.pt_next,←g] at v
  have m : (after (Z.pt R)).OnStack (Z.pt R) := .inr ⟨rfl,Nat.lt_succ_self _⟩
  have f := Appends.side C v.tail.first rfl d.symm
  refine v.extend m le_rfl f (.side C w d v.tail) ?_
  intro A u i b l p
  have z := root_slot e h b (g.symm.trans i) s.origin
  have k := z.position
  rw [←l.guide.finish] at k
  have y := l.leaf.sideStrip p k
  subst c
  exact copies_side l.guide z y v.tail d

theorem RouteRead.stop (u : EndState a E sd D)
    (C : sd.col=T) (l : sd.depth=T.path.length) :
    RouteRead a E sd rd T (ordinaryData a).t [sd.Q++[(sd.r,Tree.empty)]] D := by
  refine ⟨l.ge,?_,fun _ h => C.symm ▸ h,⟨_,.refl,u⟩,?_⟩
  · rw [l,Nat.sub_self]
    exact .stop u.leaf.bank.col
  intro p
  exact (not_le.mpr u.leaf.seen.lt p).elim

#print axioms RouteRead.side

end ScanRead
end BLBMS
