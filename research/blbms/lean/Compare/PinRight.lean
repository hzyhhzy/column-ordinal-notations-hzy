import Compare.PinStep
/-! On a minimal raw holder the complete selection survives erasing stars on the right branch. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


theorem norm_window (a : Graph) : Window a (norm a) a.length :=
  (norm_clip a).toWindow.down (by simp)

theorem norm_keeps (s : Form a) (e : i<a.length) : Keeps a (norm a) i :=
  (norm_clip a).keeps s (by simpa using e)

mutual
theorem PickCols.right {d t : Nat} {X : List Column} (A : Holder a) (R : Retrieve a)
    (V : PickCols a d t X) (D : ColPin a d t X) : PickCols (norm a) d t X := by
  match V with
  | .nil => exact .nil
  | @PickCols.cons _ _ _ Q X e l w f =>
    have P := norm_window a
    refine .cons (P.col e.bound e) ((P.depth e.bound).symm.trans l) ?_ ?_
    · by_cases v : X=[]
      · subst X
        exact PickHeads.right A R w e (fun _ _ z => z) (D.here e l)
      have m : past a t<a.length := by
        cases X with
        | nil => contradiction
        | cons => exact f.first.1.bound
      exact (norm_keeps A.ok.1.toForm m).line w e (Nat.le_refl _)
    · by_cases v : X=[]
      · subst X;exact .nil
      have m : past a t<a.length := by
        cases X with
        | nil => contradiction
        | cons => exact f.first.1.bound
      rw [←P.past_eq m]
      exact PickCols.right A R f (D.tail e l w v)
termination_by structural V

theorem PickHeads.right {t j n : Nat} {Q : Column} (A : Holder a) (R : Retrieve a)
    (V : PickHeads a t j Q) (e : IsCol a t) (b : Ahead a t j n) (D : HeadPin a t j n Q) :
    PickHeads (norm a) t j Q := by
  match V with
  | .nil => exact .nil
  | @PickHeads.cons _ _ _ i p H Q m l g w f =>
    have I := e.head m
    have P := norm_window a
    have L := (P.mem I.bound).mp m
    have z := b m l
    by_cases v : Q=[]
    · subst Q
      have h := D.plain R e m l z g w
      have d := PickCols.right A R w (D.body e m l z h)
      rw [P.depth I.bound] at d
      rw [←h,P.addr I.bound]
      exact .cons L l (.direct A.ok.norm.1.scope (P.head I.bound I)) d .nil
    have o : past a i<a.length := by
      cases Q with
      | nil => contradiction
      | cons x X =>
        cases x
        obtain ⟨y,u,k,_⟩ := f.first
        exact Nat.lt_of_le_of_lt (past_earlier_head m u k) (head_within u).bound
    have C := norm_keeps A.ok.1.toForm o
    exact .cons L l (C.gets I (Nat.le_refl _) g) (C.body I (Nat.le_refl _) w)
      (PickHeads.right A R f e (fun _ u k => past_earlier_head m u k) (D.tail e m l z g w))
termination_by structural V
end

theorem Picks.right (A : Holder a) (R : Retrieve a) (u : Picks a H)
    (v : ∀ ⦃b⦄, Smaller a b → Picks b H → False) : Picks (norm a) H :=
  PickCols.right A R u (fun _ _ s _ _ => v s)

#print axioms Picks.right

end BLBMS
