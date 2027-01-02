import Compare.Chase
import Compare.MinRead
/-! A terminal bare BTBMS head is the next actual BLBMS head. No all-star hypothesis is needed for this last gap. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


theorem HeadPin.noGap (D : HeadPin a t j n [(p,Tree.empty)]) (A : Holder a) (N : AllNext)
    (e : IsCol a t) (u : i∈heads a t) (h : j < i) (z : Ahead a t j n)
    (g : Decodes a i p) : a.length=i+1 ∧ (cell a i).addr=p ∧
    ∀ ⦃x⦄, x∈heads a t → j < x → i≤x := by
  have E := e.head u
  have w : BodyPick a i Tree.empty := PickCols.nil
  have f := D.plain (A.retrieve N) e u h (z u h) g w
  have R := Ray.direct A.ok.1.toForm E
  have r := E.parent_lt A.ok.1.scope
  rw [owner_equal u] at r
  refine ⟨D.terminal A e u h (z u h) f,f,?_⟩
  intro x m l
  apply Nat.le_of_not_lt
  intro v
  obtain ⟨y,b,q,_⟩ := A.ok.1.previous R e u m v
  have k : height a (parent a i)=p := (root_address A.ok.1.scope E.bound E.kind).2.trans f
  have c := A.chase N (e.head m) (by rw [owner_equal m];exact r) q
  rw [k] at c
  rcases c with d|⟨b,s,B,H,d⟩
  · have := D.terminal A e m l (z m l) d
    have := E.bound
    omega
  rw [owner_equal m] at H
  apply D s (z m l) B
  have T := B.col (head_mem m).1 e
  rw [←d]
  exact .cons H l (.direct s.ok.1.scope (T.head H)) .nil .nil

#print axioms HeadPin.noGap

end BLBMS
