import Compare.RestoreSide
/-! Lift the reconstruction across a containing head, including the case in which its column is the root. -/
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

theorem RouteRead.inner (v : RouteRead a E sd rd ((Z.down R U p).pt []) (x+1) X
      (push D ((Z.pt R).num 0) U (some p)))
    (e : stopData E=some sd) (h : rootData E=some rd)
    (s : Site E Z R [U++[(p,.node X)]] D o) (g : height a c=(Z.pt R).num 0)
    (C : IsCol a c) (w : PickHeads a c c (U++[(p,.node X)]))
    (y : Fits a c (lastIx a c U) p (.node X) x) (a1 : (cell a x).addr=p)
    (d : (cell a (x+1)).depth=(cell a x).depth+1) :
    RouteRead a E sd rd (Z.pt R) c [U++[(p,.node X)]] D := by
  rw [Branch.pt_child,←g] at v
  have b := v.depth
  have j : (inside (Z.pt R) U.length).path.length=Z.path.length+1 := by
    simp [inside,Branch.pt]
  rw [j] at b
  have r := v.tail
  rw [j,←Nat.sub_sub] at r
  have m : (inside (Z.pt R) U.length).OnStack (Z.pt R) :=
    .inl ⟨(Z.pt R).path.length,(Z.pt R).col,U.length,by simp [inside],by simp [inside],le_rfl⟩
  obtain ⟨_,_,end'⟩ := v.endAt
  have f := Appends.first end'.leaf.bank.ok.1.scope (C.head y.mem) r.first d
  rw [owner_equal y.mem] at f
  refine v.extend m (by rw [j];exact Nat.le_succ _) f ?_ ?_
  · have e1 : sd.depth-(Z.pt R).path.length=sd.depth-Z.path.length-1+1 := by
      change sd.depth-Z.path.length=_
      omega
    rw [e1]
    exact .inner C y.mem a1 (greedy_strip (U:=[]) (V:=U) w y.later) d r
  intro A u i on l p'
  have z := root_slot e h on (g.symm.trans i) s.origin
  have k := z.position
  rw [←l.guide.finish] at k
  have l1 := r.inside (x:=x) ⟨Nat.lt_succ_self _,inside_now (C.head y.mem) r.first d⟩
  subst c
  have bound := l.leaf.active y.mem l1.2
  have strip := l.leaf.interval p' k y.later
  exact copies_owner l.guide z strip y.mem bound a1 r d

#print axioms RouteRead.inner

end ScanRead
end BLBMS
