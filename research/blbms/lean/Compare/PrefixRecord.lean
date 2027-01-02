import Compare.SafePath
import Compare.LastGap
/-! The whole prefix ledger follows the greedy reading of the original candidate. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}

theorem Bank.gather (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (v : Bank a E D t) (f : Focus a Z R d t) (e : (cell a t).depth=d)
    (s : Site E Z R ((U++V)::X) D o) (g : height a t=(Z.pt R).num 0)
    (y : PickHeads a t t (U++V)) :
    Record a E D t U ∧ ∃ k, RowFocus a Z R t U k := by
  induction U using List.reverseRecOn generalizing V with
  | nil => exact ⟨.nil,_,f.row v.col e⟩
  | append_singleton U z ih =>
    obtain ⟨p,H⟩ := z
    simp only [List.append_assoc,List.singleton_append] at y s
    obtain ⟨w,k,P⟩ := ih s y
    have m := representative y
    have u := fixed_at F M l P s g m
    exact ⟨v.record w u.here,_,P.next m⟩

theorem Bank.gather_all (F : BasicFacts) (M : LeastRead a (Candidate B)) (l : B<E)
    (v : Bank a E D t) (f : Focus a Z R d t) (e : (cell a t).depth=d)
    (s : Site E Z R (Q::X) D o) (g : height a t=(Z.pt R).num 0)
    (y : PickHeads a t t Q) : Record a E D t Q := by
  exact (gather (U:=Q) (V:=[]) F M l v f e (by simpa using s) g (by simpa using y)).1

#print axioms Bank.gather_all

end ScanRead
end BLBMS
