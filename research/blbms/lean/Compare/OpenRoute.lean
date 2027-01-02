import Compare.RestoreOwner
/-! The context used to follow the actual stopping algorithm. It carries both the leftmost readings and their legal stack. -/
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

structure OpenRoute (a : Graph) (E : Forest) (sd : StopData) (Z : Branch)
    (R X : List Column) (D : Stack) (o : Option Nat) (d t : Nat) : Prop where
  bank : Bank a E D t
  focus : Focus a Z R d t
  site : Site E Z R X D o
  reads : PickCols a d t X
  pos : height a t=(Z.pt R).num 0
  whole : E=Z.out (R++X)
  stop : stopF Z.path (.node (R++X))=some sd

theorem OpenRoute.next (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (v : OpenRoute a E sd Z R (Q::G::X) D o d t) :
    OpenRoute a E sd Z (R++[Q]) (G::X) (push D ((Z.pt R).num 0) Q none) o d (past a t) := by
  obtain ⟨C,e,r,u⟩ := v.reads.first
  obtain ⟨C',e',_⟩ := u.first
  have recd := Bank.gather_all F M l v.bank v.focus e v.site v.pos r
  have g := v.site.good.first.2.1.sound
  rw [←v.pos] at g
  have n := v.bank.next recd g C' (e'.trans e.symm)
  rw [v.pos] at n
  refine ⟨n,v.focus.next C e r,v.site.next,u,?_,by simpa using v.whole,by simpa using v.stop⟩
  rw [Branch.pt_next,after_num,←v.pos]
  exact (Appends.side C C' rfl (e.trans e'.symm)).succ

theorem OpenRoute.down (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (v : OpenRoute a E sd Z R [U++[(p,.node (G::X))]] D o d t) :
    ∃ x, Fits a t (lastIx a t U) p (.node (G::X)) x ∧ (cell a x).addr=p ∧
      OpenRoute a E sd (Z.down R U p) [] (G::X)
        (push D ((Z.pt R).num 0) U (some p)) (some ((Z.pt R).num 0)) ((cell a x).depth+1) (x+1) := by
  obtain ⟨C,e,r,_⟩ := v.reads.first
  obtain ⟨w,k,P⟩ := Bank.gather F M l v.bank v.focus e v.site v.pos r
  have y := representative r
  have m := v.site.good.first.2.1.before.sound
  have g := v.site.good.first.2.1.toward.first.1
  rw [←v.pos] at m g
  have T := M.toHolder.retrieve F.all
  have L := M.pin (H:=E) ⟨legal_of_inL v.bank.legal,l.le⟩
  rw [v.whole] at L
  have pin := P.pin (V:=[(p,.node (G::X))]) (remain r) L
  have f := pin.plain T C y.mem y.later (P.bound y.mem y.later) y.addr y.body
  have I := y.body.first
  have n := v.bank.child w m g y.mem y.addr I.1 I.2.1
  rw [v.pos] at n
  refine ⟨_,y,f,n,P.descend T y,v.site.child,y.body,?_,v.whole,?_⟩
  · rw [Branch.pt_child,inside_num,←v.pos]
    have a1 := (Appends.first v.bank.ok.1.scope (C.head y.mem) I.1 I.2.1).succ
    rwa [owner_equal y.mem] at a1
  have q := v.stop
  rw [stopF_snoc,if_neg (by simp [Tree.empty])] at q
  exact q

#print axioms OpenRoute.down

end ScanRead
end BLBMS
