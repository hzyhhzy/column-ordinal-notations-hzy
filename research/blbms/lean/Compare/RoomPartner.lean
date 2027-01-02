import Compare.RoomBuilt
/-! The last column in each new block returns to its outer head. Completion supplies a partner for every earlier outer head. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace SeedRoom

/-- A copy with one inner return, after all forced insertions. -/
structure ReturnAt (b : Graph) (x : Nat) : Prop where
  whereAt : x∈heads b 1
  below : parent b x=0
  child : IsCol b (x+1)
  deeper : (cell b (x+1)).depth=(cell b x).depth+1
  path : ∃ y, y∈heads b (x+1) ∧ ∃ c, Ray b y 1 x c

theorem link (D : Multiple b (k+1) f) :
    ReturnAt b (f (group.e+(k+1)*group.width)) := by
  have M := ready.overlay D
  let m := (k+1)*group.width
  have E : 2+m∈heads (group.copies (k+2)) 1 :=
    (M.root_heads (Nat.le_refl _) (head_within markTwo).bound).mpr markTwo
  have P := (D.trace.mem (head_within E).bound M.target.col.bound).mpr E
  have fix : f 1=1 := D.fixed (by decide : 1<group.v)
  change f (2+m)∈heads b (f 1) at P
  rw [fix] at P
  have L : 2≤3 := by decide
  have C := M.col L inner
  have c := D.trace.col C
  have q : f (2+m)+1=f (3+m) := by
    have p : fence f (3+m)=f (3+m) := D.trace.fence_col C
    rwa [show 3+m=2+m+1 by omega,fence,show 2+m+1=3+m by omega] at p
  have H : 4+m∈heads (group.copies (k+2)) (3+m) :=
    (M.heads L (by decide : 2≤4) inner.bound (head_within markFour).bound).mpr markFour
  have U := (D.trace.mem (head_within H).bound C.bound).mpr H
  have T : parent b (f (2+m))=parent core 2 := (M.first_edge markTwo).1
  have V := Ray.direct D.trace.source.toForm (C.head H)
  obtain ⟨g,h,_⟩ := M.edges (by decide : 2≤4) (inner.head markFour)
  change dest (group.copies (k+2)) (4+m)=leap 2 m 2 at g
  change parent (group.copies (k+2)) (4+m)=leap 2 m 1 at h
  rw [leap_upper (Nat.le_refl _)] at g
  rw [leap_lower (by decide : 1<2)] at h
  rw [g,h] at V
  have v := D.trace.ray V
  rw [fix] at v
  change ReturnAt b (f (2+m))
  refine ⟨P,T.trans (by decide),q.symm ▸ c,?_,?_⟩
  · rw [q,D.trace.depth C.bound,D.trace.depth (head_within E).bound]
    exact (M.depth L inner.bound).trans (by
      exact (show (cell core 3).depth+0=(cell core 2).depth+0+1 by decide).trans
        (congrArg (·+1) (M.depth (Nat.le_refl _) (head_within markTwo).bound).symm))
  rw [q]
  exact ⟨_,U,_,v⟩

theorem partner (D : Multiple b k f) (u : ReturnAt b x) (h : y∈heads b 1)
    (l : y<x) :
    ∃ z, z∈heads b (x+1) ∧ StarRows b y z := by
  obtain ⟨w,m,c,r⟩ := u.path
  have e := u.child.head m
  have p := D.done.2.bridge e ⟨rowB D,.inr h⟩ r ⟨Nat.ne_of_gt (head_mem h).1,.inr l⟩
  dsimp only at p
  rw [owner_equal m] at p
  refine ⟨_,p.1,D.done,u.child.head p.1,?_⟩
  rw [owner_equal h];exact p.2.2

end SeedRoom

end BLBMS
