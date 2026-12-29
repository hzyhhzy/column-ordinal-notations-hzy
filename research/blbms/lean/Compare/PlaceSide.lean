import Compare.JoinLeft
/-! Assemble a copy when the root has a successor in its own list of columns. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}

def Installed (O : Ordinary) (n k : Nat) (Z : Forest) : Prop :=
  PickCols (O.pending n) ((cell O.proto O.t).depth+k*O.dropDepth) (O.target k) Z.cols

def previous (O : Ordinary) (k : Nat) (Q : Column) :=
  Tree.mapCol (shiftVal (height O.a O.r) (k*O.dropAddr)) Q

def shiftedRow (O : Ordinary) (k : Nat) (U : Column) :=
  newRoot (height O.a O.r) (k*O.dropAddr) U

def filled (O : Ordinary) (k : Nat) (Z : Forest) (d : Nat) (X : List Column) :=
  replaceAt (height O.a O.r) (k*O.dropAddr) Z d (.node X)

theorem shared_col (A : Ordinary.Base O) (u : k≤n) : IsCol (O.pending n) (O.target k) :=
  (pending_same A.toReady u).key.col (A.pending k).col.bound (A.pending k).col

theorem place_side (A : Ordinary.Base O) (u : k+1≤n)
    (s : Strip O.proto O.t (O.t+1) O.v Q)
    (g : Strip O.proto O.r O.q h V)
    (T : Ribbon O.proto O.t (past O.proto O.r) d X)
    (j : (cell O.proto (past O.proto O.r)).depth=(cell O.proto O.r).depth)
    (y : Installed O n (k+1) B) :
    Installed O n k (.node ((previous O k Q ++ shiftedRow O (k+1) V)::
      (filled O (k+1) B d X).cols)) := by
  have b := (Nat.le_succ k).trans u
  have w := (A.pending k).paste.source
  refine .cons (shared_col A b) (pending_depth A b) (join_left A u s ?_) ?_
  · apply (root_ship A u g le_rfl).read
    have := w.beginLt;omega
  rw [shared_end A u T.first.bound,←pending_depth A b,join_depth A u,←j]
  exact T.plug (f:=(·+(k+1)*O.width)) A.old_ok.1.1.scope
    (block_delivery A u) (fun _ _ => rfl) w.inside y

#print axioms place_side

end ScanRead
end BLBMS
