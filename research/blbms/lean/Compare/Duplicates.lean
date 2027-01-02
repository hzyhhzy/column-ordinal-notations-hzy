import Compare.Passes
/-! A finite run of equal entries keeps the active tests, including tests inside each copy. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


def Supports (D A : Stack) : Prop :=
  ∀ ⦃W n p⦄, Allows D W n p → Allows A W n p

theorem Supports.up (u : Supports D A) (n : Nat) (Q : Column) (o : Option Nat) :
    Supports (push D n Q o) (push A n Q o) := by
  intro W x p e
  by_cases z : x=n
  · subst x;simpa only [Allows,push_here] using e
  simpa only [Allows,push,if_neg z] using
    u (n:=x) (W:=W) (p:=p) (by simpa only [Allows,push,if_neg z] using e)

theorem Supports.more : Supports (push D n Q o) (push D n (Q++V) o) := by
  intro W x p e
  by_cases z : x=n
  · subst x
    simp only [Allows,push_here] at *
    rcases e with e|⟨U,H,F,e,h⟩
    · exact .inl e
    exact .inr ⟨U,H,F++V,by rw [e];simp,h⟩
  simpa only [Allows,push,if_neg z] using e

theorem Way.transfer (h : Way D W x y) (u : Supports D A) : Way A W x y := by
  induction h with
  | refl => exact .refl
  | step e _ ih => exact .step (u e) ih

mutual
theorem LegalCols.transfer {D A : Stack} {n : Nat} {o : Option Nat} {X : List Column}
    (h : LegalCols D n o X) (u : Supports D A) : LegalCols A n o X := by
  match h with
  | .nil => exact .nil
  | .cons e v w => exact .cons e (LegalHeads.transfer v u) (LegalCols.transfer w (u.up _ _ _))
termination_by structural h

theorem LegalHeads.transfer {D A : Stack} {n : Nat} {Q U : Column}
    (h : LegalHeads D n Q U) (u : Supports D A) : LegalHeads A n Q U := by
  match h with
  | .nil => exact .nil
  | .cons e v w =>
    exact .cons ⟨e.1,e.2.transfer u⟩
      (LegalCols.transfer v (u.up _ _ _)) (LegalHeads.transfer w u)
termination_by structural h
end

theorem copies (t : Pass D n U p) (v : LegalCols (push D n U (some p)) (n+1) (some n) H.cols)
    (k : Nat) : LegalHeads D n U (List.replicate k (p,H)) := by
  induction k generalizing U with
  | zero => exact .nil
  | succ k ih =>
    rw [List.replicate_succ]
    refine .cons t v (ih ⟨t.1,?_⟩ (v.transfer Supports.more))
    rw [prev_last]
    exact .refl

theorem LegalHeads.put (h : LegalHeads D n F U) (g : LegalHeads D n (F++U) Q) :
    LegalHeads D n F (U++Q) := by
  induction U generalizing F with
  | nil => simpa using g
  | cons z U ih =>
    rcases z with ⟨p,H⟩
    exact .cons h.first.1 h.first.2.1 (ih h.first.2.2 (by simpa using g))

theorem LegalHeads.repeat (h : LegalHeads D n [] (U++(p,H)::V)) (k : Nat) :
    LegalHeads D n [] (U++List.replicate k (p,H)) := by
  apply h.before.put
  simpa using copies h.toward.first.1 h.toward.first.2.1 (H:=H) k

theorem Begins.swap (u : Begins o (U++(p,H)::V)) : Begins o (U++(p,J)::Q) := by
  intro r e
  obtain ⟨s,K,X,l,m⟩ := u _ e
  cases U with
  | nil => simp at l;exact ⟨_,_,_,rfl,l.1.1.symm ▸ m⟩
  | cons y U =>
    rcases y with ⟨q,G⟩
    simp at l;exact ⟨_,_,_,rfl,l.1.1.symm ▸ m⟩

theorem repeat_legal (h : LegalCols D n o ((U++(p,H)::V)::X)) (k : Nat) :
    LegalCols D n o [U++List.replicate (k+1) (p,H)] := by
  refine .cons ?_ (h.first.2.1.repeat _) .nil
  rw [List.replicate_succ]
  exact h.first.1.swap

end ScanRead
end BLBMS
