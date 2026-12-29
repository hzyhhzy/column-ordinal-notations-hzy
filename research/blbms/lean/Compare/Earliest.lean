import Compare.Passes
/-! Reduction of permissive paths to the first responding heads. The proof uses only earlier cut tests, with no well-foundedness assumption on raw syntax. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


def Reaches (D : Stack) (W : Query) (n : Nat) (U : Column) (p : Nat) : Prop :=
  ((D n)=(U,some p)) ∨ ∃ H V, (D n).1=U++(p,H)::V ∧ W<mass n (U++[(p,H)])

def Hit (D : Stack) (W : Query) (n p : Nat) : Prop :=
  ∃ U, mass n U ≤ W ∧ Reaches D W n U p

theorem Reaches.allows (e : Reaches D W n U p) : Allows D W n p := by
  rcases e with e|⟨H,V,t,l⟩
  · exact .inl (by rw [e])
  exact .inr ⟨U,H,V,t,l⟩

theorem Hit.allows (e : Hit D W n p) : Allows D W n p := by
  obtain ⟨_,_,h⟩ := e
  exact h.allows

theorem Secure.test (S : Secure D n) (l : x<n) (g : Reaches D W x U p) :
    Pass D x U p := by
  rcases g with e|⟨H,V,r,_⟩
  · have q := (S l).2 (p:=p) (by rw [e])
    rwa [e] at q
  exact (S l).1 r

theorem seek (S : Secure D n) (l : x<n) (g : Reaches D W x U p) :
    ∃ q, Hit D W x q ∧ Way D W q p := by
  induction U using List.reverseRecOn generalizing p with
  | nil =>
    exact ⟨p,⟨[],le_of_not_gt (List.not_lt_nil W),g⟩,.refl⟩
  | append_singleton U v ih =>
    rcases le_or_gt (mass x (U++[v])) W with h|h
    · exact ⟨p,⟨_,h,g⟩,.refl⟩
    rcases v with ⟨q,H⟩
    have a := (S.test l g).2.lower h.le
    rw [prev_last] at a
    have m : Reaches D W x U q := by
      right
      rcases g with e|⟨J,V,r,_⟩
      · exact ⟨H,[],by rw [e],h⟩
      exact ⟨H,(p,J)::V,by rw [r];simp,h⟩
    obtain ⟨t,b,z⟩ := ih m
    exact ⟨t,b,z.join a⟩

theorem Allows.seek (e : Allows D W x p) (S : Secure D n) (l : x<n) :
    ∃ q, Hit D W x q ∧ Way D W q p := by
  rcases e with e|⟨U,H,V,r,h⟩
  · exact ScanRead.seek (U:=(D x).1) S l (.inl (by rw [←e]))
  exact ScanRead.seek (U:=U) S l (.inr ⟨H,V,r,h⟩)

theorem Way.first (P : Way D W x y) (S : Secure D n) (l : x<n) (h : x≠y) :
    ∃ q, Hit D W x q ∧ Way D W q y := by
  cases P with
  | refl => contradiction
  | step e q =>
    obtain ⟨r,a,b⟩ := e.seek S l
    exact ⟨r,a,b.join q⟩

theorem Way.exactPath (P : Way D W x y) (S : Secure D n) (l : x<n) :
    Relation.ReflTransGen (Hit D W) x y := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x=y
    · subst y; exact .refl
    obtain ⟨q,a,b⟩ := P.first S l h
    have u := S.lower l a.allows
    exact .head a (ih q u b (u.trans l))

theorem Way.end_lt (P : Way D W x y) (S : Secure D n) (l : x<n) :
    y<n := (P.le_of S l).trans_lt l

end ScanRead
end BLBMS
