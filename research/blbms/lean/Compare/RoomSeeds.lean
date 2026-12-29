import Compare.RoomRaise
import Compare.MinRead
/-! Unboundedly long BTBMS seeds in a fixed strict BLBMS initial segment. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace SeedRoom
open BTBMS (branch seed)

theorem tall (D : Multiple b k f) : PickHeads b 1 1 (branch 0 (k+1)) := by
  induction k generalizing b f with
  | zero =>
    have e := ready.origin D
    have s := D.done.1.scope
    rw [←e] at s ⊢
    exact .cons markTwo (by decide) (.direct s (row.head markTwo))
      (.cons inner (by decide)
        (.cons markFour (by decide) (.direct s (inner.head markFour)) .nil .nil) .nil) .nil
  | succ k ih =>
    obtain ⟨a,g,V,W⟩ := ready.earlier D
    have G := ih V
    rw [branch] at G
    obtain ⟨y,m,_,_,h,_⟩ := G.first
    have t := W.same.keeps V.done.1.toForm
    have l := (head_within m).bound
    refine raise D (link D) ((t.mem l).mp m) ?_ (t.body ((rowB V).head m) (past_le _ _) h)
    have u := W.size
    rw [ready.copy_len] at u
    rw [u] at l
    exact Nat.lt_of_lt_of_le l (D.trace.between _).2

theorem space (N : AllNext) (m : Nat) :
    ∃ b, Smaller shell b ∧ Picks b (BTBMS.seed m) := by
  match m with
  | 0 =>
    obtain ⟨b,f,S,D⟩ := built N 0
    have T := (read D (tall D)).first
    exact ⟨b,S,.cons T.1 T.2.1 .nil .nil⟩
  | 1 =>
    obtain ⟨b,f,S,D⟩ := built N 0
    have G := tall D
    rw [branch] at G
    obtain ⟨x,e,l,g,_⟩ := G.first
    exact ⟨b,S,read D (PickHeads.cons (H:=Tree.empty) e l g .nil .nil)⟩
  | k+2 =>
    obtain ⟨b,f,S,D⟩ := built N k
    exact ⟨b,S,read D (tall D)⟩

theorem least (F : BasicFacts) (P : Forest → Prop) (h : P (BTBMS.seed m)) :
    ∃ a, LeastRead a P ∧ Less (canon a) (canon shell) := by
  obtain ⟨b,S,Q⟩ := space F.all m
  obtain ⟨a,A,H⟩ := S.toHolder.minRead F (P:=P) ⟨_,h,Q⟩
  refine ⟨a,A,?_⟩
  rcases H with e|l
  · exact e.symm ▸ S.less
  exact l.trans S.less

#print axioms least
end SeedRoom

end BLBMS
