import Compare.Ends
/-! In a minimal reading, the final chosen head runs all the way to the physical end, whatever its body. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


mutual
theorem ColPin.end_bound {d t n : Nat} {X : List Column}
    (A : Holder a) (R : Retrieve a)
    (v : PickCols a d t X) (D : ColPin a d t X) (m : X≠[])
    (p : t≤n) (u : BelowDepth a n d) : a.length≤n := by
  match v with
  | .nil => contradiction
  | @PickCols.cons _ _ _ Q X e l w g =>
    obtain ⟨j,k⟩ := low_past e l p u
    by_cases r : X=[]
    · subst X
      by_cases h : Q=[]
      · subst Q;rw [D.terminal A e l];exact j
      exact Nat.le_trans (HeadPin.end_bound A R e (fun _ _ h => h) w (D.here e l) h) k
    exact ColPin.end_bound A R g (D.tail e l w r) r k u
termination_by structural v

theorem HeadPin.end_bound {t j n : Nat} {Q : Column} (A : Holder a) (R : Retrieve a)
    (e : IsCol a t) (b : Ahead a t j n)
    (v : PickHeads a t j Q) (D : HeadPin a t j n Q) (m : Q≠[]) :
    a.length≤past a t := by
  match v with
  | .nil => contradiction
  | @PickHeads.cons _ _ _ i p H Q g l f w z =>
    by_cases r : Q=[]
    · subst Q
      have d := D.plain R e g l (b g l) f w
      apply Nat.le_trans _ (head_within g).nested
      by_cases q : H.cols=[]
      · have h : H=Tree.empty := by cases H;rw [Tree.cols] at q;rw [q];rfl
        subst H
        rw [D.terminal A e g l (b g l) d]
        exact past_gt (e.head g).bound
      exact ColPin.end_bound A R w (D.body e g l (b g l) d) q (past_gt (e.head g).bound)
        (fun u => Nat.lt_succ_of_le (past_depth u))
    exact HeadPin.end_bound A R e (fun _ h k => past_earlier_head g h k)
      z (D.tail e g l (b g l) f w) r
termination_by structural v
end

theorem HeadPin.saturates (D : HeadPin a t j n [(p,H)]) (A : Holder a) (R : Retrieve a)
    (e : IsCol a t) (u : i∈heads a t) (h : j < i) (m : n ≤ i)
    (g : Decodes a i p) (w : BodyPick a i H) : a.length≤past a i := by
  have s := D.plain R e u h m g w
  by_cases q : H.cols=[]
  · have r : H=Tree.empty := by cases H;rw [Tree.cols] at q;rw [q];rfl
    subst H
    rw [D.terminal A e u h m s]
    exact past_gt (e.head u).bound
  exact ColPin.end_bound A R w (D.body e u h m s) q (past_gt (e.head u).bound)
    (fun v => Nat.lt_succ_of_le (past_depth v))

theorem HeadPin.clear (D : HeadPin a t j n [(p,H)]) (A : Holder a) (R : Retrieve a)
    (E : Exposed a) (e : IsCol a t) (u : i∈heads a t) (h : j < i) (m : n ≤ i)
    (g : Decodes a i p) (w : BodyPick a i H) : ¬ marked a i := by
  intro z
  exact Nat.not_lt_of_le (D.saturates A R e u h m g w) (E (e.head u).bound z)

end BLBMS
