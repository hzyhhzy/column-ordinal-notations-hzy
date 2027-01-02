import Compare.Ship
import Compare.MinRead
/-! In every completed special child, read as many copies of the shortened entry as were requested. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


theorem PickHeads.snoc (A : Form a) (S : Same a b a.length) (e : IsCol a t)
    (z : j<a.length) (q : PickHeads a t j Q) (w : x∈heads b t)
    (l : a.length≤x) (g : Decodes b x p) (r : BodyPick b x H) :
    PickHeads b t j (Q++[(p,H)]) := by
  induction Q generalizing j with
  | nil => exact .cons w (Nat.lt_of_lt_of_le z l) g r .nil
  | cons v Q ih =>
    rcases v with ⟨s,J⟩
    obtain ⟨i,m,h,f,u,d⟩ := q.first
    have T := S.keeps A
    have E := e.head m
    exact .cons ((T.mem E.bound).mp m) h (T.gets E (past_le _ _) f)
      (T.body E (past_le _ _) u) (ih E.bound d)

theorem Spread.body (P : Spread a b f) (e : IsHead a i) (u : BodyPick a i H) :
    BodyPick b (f i) H := by
  have p := P.delivery.body (Nat.zero_le _) e u
  rwa [BTBMS.Scan.treeMap_id] at p

namespace Special.Ready
variable {s : Special} (A : Ready s)
include A

theorem repeated (D : Built (s.copies (k+1)) b s.v f)
    (w : Decodes s.proto s.e p) (u : BodyPick s.proto s.e H)
    (z : j<s.e) : PickHeads b s.slot j (List.replicate (k+1) (p,H)) := by
  have E := A.pre.column.head A.pre.atRoot
  induction k generalizing b f with
  | zero =>
    rw [←A.origin D]
    exact .cons A.pre.atRoot z w u .nil
  | succ k ih =>
    obtain ⟨a,g,V,S⟩ := A.earlier D
    have L := A.fit k
    have M := A.panel k
    have v : renumber s.proto (s.copies (k+2)) s.slot s.slot=id := by
      unfold renumber
      rw [←(L.old.keeps A.done.toForm).height A.sl]
      funext i
      simp [BTBMS.shiftVal]
    have h := L.delivery M
    rw [v] at h
    have q := h.body (Nat.le_refl _) E u
    rw [BTBMS.Scan.treeMap_id] at q
    have t := h.gets (Nat.le_refl _) E w
    let d := (k+1)*s.width
    have r := L.root_head A.pre.atRoot
    have m := (D.trace.mem (head_within r).bound L.target.col.bound).mpr r
    rw [D.fixed (Nat.lt_trans A.sl A.lt)] at m
    have T := D.trace.body (L.target.col.head r) q
    have G := D.trace.decoded (L.target.col.head r) t
    rw [List.replicate_succ']
    refine PickHeads.snoc V.done.1.toForm S.same (A.good V).column ?_ (ih V) m ?_ G T
    · have l := V.same.right
      exact Nat.lt_of_lt_of_le (Nat.lt_trans z A.lt) l
    rw [S.size,A.copy_len,leap_upper (Nat.le_refl _)]
    exact (D.trace.between _).2

end Special.Ready

end BLBMS
