import Compare.PlaceSide
/-! Assemble a copy when the root owns the open height. Its parent address remains fixed. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}

theorem place_owner (A : Ordinary.Base O) (u : k+1≤n)
    (s : Strip O.proto O.t (O.t+1) O.v Q)
    (g : Strip O.proto O.r O.q x V)
    (m : x∈heads O.proto O.r) (l : O.q≤x) (addr : (cell O.proto x).addr=p)
    (T : Ribbon O.proto O.t (x+1) d X)
    (j : (cell O.proto (x+1)).depth=(cell O.proto x).depth+1)
    (y : Installed O n (k+1) B) :
    Installed O n k (.node [previous O k Q ++ shiftedRow O (k+1) V ++
      [(p,filled O (k+1) B d X)]]) := by
  have b := (Nat.le_succ k).trans u
  have w := (A.pending k).paste.source
  have D := block_delivery A u
  have F := w.col.head m
  have S : Form O.proto := A.old_ok.1.1.toForm
  have e : Decodes O.proto x p := addr ▸ Decodes.direct S.scope F
  have a1 := decoded_lt S w.col m e
  rw [←A.prefix.key.height A.rv] at a1
  have a2 := D.gets l F e
  rw [shiftVal,if_neg (not_le.mpr a1)] at a2
  refine .cons (shared_col A b) (pending_depth A b) ?_ .nil
  rw [List.append_assoc]
  apply join_left A u s
  apply (root_ship A u g le_rfl).chain _ (shared_head A u m l) le_rfl (Nat.add_le_add_right l _) a2
  · unfold BodyPick
    have v := D.depth l F.bound

    rw [v,Nat.add_right_comm,←j,Nat.add_right_comm x _ 1]
    exact T.plug (f:=(·+(k+1)*O.width)) S.scope D (fun _ _ => rfl) (Nat.le.step l) y
  have := w.beginLt
  omega

theorem installed_loop (f : Nat → Forest → Forest)
    (w : ∀ ⦃k B⦄, k+1≤n → Installed O n (k+1) B → Installed O n k (f (k+1) B))
    (b : k≤n) (z : Installed O n k B) : Installed O n 0 (ordLoop f k B) := by
  induction k generalizing B with
  | zero => exact z
  | succ k ih => exact ih ((Nat.le_succ k).trans b) (w b z)

#print axioms place_owner

end ScanRead
end BLBMS
