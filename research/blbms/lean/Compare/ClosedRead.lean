import Compare.CarryRead
/-! Preserve all closed side branches at any given cut. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


def BelowDepth (a : Graph) (n d : Nat) := n<a.length → (cell a n).depth<d

theorem low_past (e : IsCol a t) (h : (cell a t).depth=d) (l : t≤n)
    (v : BelowDepth a n d) : t<n ∧ past a t≤n := by
  have p := e.bound
  by_cases f : n<a.length
  · have := v f
    have w : t<n := by rcases Nat.eq_or_lt_of_le l with rfl|m <;> omega
    exact ⟨w,past_min w f (by omega)⟩
  have := past_le a t
  omega

namespace Keeps
variable (D : Keeps a b n)

mutual
theorem cols {n d t : Nat} {X : List Column} (D : Keeps a b n) (V : PickCols a d t X) (l : t≤n)
    (v : BelowDepth a n d) : PickCols b d t X := by
  match V with
  | .nil => exact .nil
  | @PickCols.cons _ _ _ Q X e h w f =>
    obtain ⟨p,q⟩ := low_past e h l v
    refine .cons (D.col p e) ((D.depth p).symm.trans h) (line D w e q) ?_
    by_cases r : past a t<n
    · rw [←D.past_eq r]
      exact cols D f q v
    cases X with
    | nil => exact .nil
    | cons Q X =>
      have z := (low_past f.first.1 f.first.2.1 q v).1
      contradiction
termination_by structural V

theorem line {n t j : Nat} {Q : Column} (D : Keeps a b n) (V : PickHeads a t j Q) (e : IsCol a t)
    (l : past a t≤n) : PickHeads b t j Q := by
  match V with
  | .nil => exact .nil
  | @PickHeads.cons _ _ _ i p H Q w h q u r =>
    have E := e.head w
    have m := Nat.le_trans (head_within w).nested l
    have z := Nat.lt_of_lt_of_le (past_gt E.bound) m
    refine .cons ((D.mem z).mp w) h (D.gets E m q) ?_ (line D r e l)
    rw [←D.depth z]
    apply cols (D.down m) u (past_gt E.bound)
    exact fun v => Nat.lt_succ_of_le (past_depth v)
termination_by structural V
end

include D in
theorem body (e : IsHead a i) (l : past a i≤n) (q : BodyPick a i H) : BodyPick b i H := by
  unfold BodyPick
  rw [←D.depth (Nat.lt_of_lt_of_le (past_gt e.bound) l)]
  exact cols (D.down l) q (past_gt e.bound) (fun v => Nat.lt_succ_of_le (past_depth v))

end Keeps

end BLBMS
