import BLBMS.FirstCopy

namespace BLBMS
set_option autoImplicit false

variable {a b u : Graph} {n : Nat}

theorem readable_ordinary (e : (cell a (a.length-1)).column = false)
    (w : readable a (n+1)) (d : (cell a (a.length-1)).goal = (ordinaryData a).r) :
    past a (ordinaryData a).r ≤ (ordinaryData a).t := by
  change (cell a (a.length-1)).goal = parent a (a.length-1) at d
  simp [readable,e,d] at w
  exact w.2

theorem readable_scope (w : readable a n) : inScope a := (Bool.and_eq_true _ _ |>.mp w).1

theorem ordinary_less (h : 0 < a.length) (d : check a = .done)
    (w : readable a n) (e : (cell a (a.length-1)).column = false)
    (k : Complete ((ordinaryData a).raw n) u) : Less u a := by
  let o := ordinaryData a
  have v : a.length = o.v+1 := by change a.length = a.length-1+1; omega
  have s := readable_scope w
  obtain ⟨l,_,_,_⟩ := root_order (o:=o) rfl s v e
  have p : o.v < a.length := by omega
  have z : o.v ≤ o.a.length := Nat.le_of_lt p
  cases n with
  | zero =>
    rw [Ordinary.raw_zero] at k
    exact completed_shorter (k:=o.t) d (by omega) k
  | succ n =>
    by_cases g : (cell a o.v).goal = o.r
    · have q : o.q = past a o.r := by
        change (cell a (a.length-1)).goal = parent a (a.length-1) at g
        simp [o,ordinaryData,g]
      have y : o.q ≤ o.t := q ▸ readable_ordinary e w g
      have m := moved_end_lt (o:=o) rfl s v e q y
      rcases Nat.eq_or_lt_of_le y with x|x
      · cases n with
        | zero =>
          rw [Ordinary.raw_one_end x (Nat.le_of_lt l)] at k
          exact completed_shorter d p k
        | succ n =>
          rw [x] at m
          exact Complete.below_old_head p d (o.front_left n x l z) m k
      · exact Complete.below_old_head p d (o.front_right n x (Nat.le_of_lt l) z) m k
    · have q : o.q = (cell a o.v).goal := by
        change (cell a (a.length-1)).goal ≠ parent a (a.length-1) at g
        simp [o,ordinaryData,g]
      have m : o.q ∈ heads a o.r := q ▸ (last_goal d v e).resolve_left g
      have x : o.q < o.t := head_before s v e m
      exact Complete.below_old_head p d (o.front_right n x (Nat.le_of_lt l) z)
        (moved_head_lt (o:=o) rfl s v e m) k

theorem special_front {s : Special} (l : s.e < s.v) (b : s.v ≤ s.a.length) (k : Nat) :
    ∃ z, Front (s.a.take s.v) (s.copies (k+2)) z ∧
      z.depth = (cell s.a s.e).depth := by
  have h : s.copies 2 <+: s.copies (k+2) := by
    induction k with
    | zero => exact List.prefix_rfl
    | succ k ih =>
      rw [show k+1+2=k+2+1 by omega,s.copies_succ (k+2)]
      exact ih.trans ⟨_,rfl⟩
  obtain ⟨xs,e⟩ := part_cons l b
  let f := fun z : Cell => if z.column || z.goal < s.e then z
    else {z with goal := z.goal + 1*s.width}
  refine ⟨f (cell s.a s.e),Front.extend ?_ h,?_⟩
  · rw [s.copies_succ 1,s.first (Nat.le_of_lt l)]
    exact ⟨xs.map f,by rw [Special.block,e];rfl⟩
  · unfold f; split <;> rfl

theorem special_less (h : 0 < a.length) (d : check a = .done)
    (w : inScope a) (e : (cell a (a.length-1)).depth ≠ 0)
    (k : Complete ((specialData a).raw n) u) : Less u a := by
  let s := specialData a
  have p : s.v < a.length := by change a.length - 1 < a.length; omega
  have v : s.v ≤ s.a.length := Nat.le_of_lt p
  have j : (cell a s.e).depth+1 = (cell a s.v).depth := (scope_at w p).1.resolve_left e
  have l : s.e < s.v := by
    apply Nat.lt_of_le_of_ne (owner_le a _)
    intro eq
    change s.e = s.v at eq
    rw [eq] at j; omega
  unfold Special.raw at k
  cases x : n + s.extra with
  | zero =>
    rw [x] at k
    have t : s.copies 0 = a.take s.e := by simp [Special.copies,s,specialData]
    rw [t] at k
    exact completed_shorter d (Nat.lt_trans l p) k
  | succ i =>
    rw [x] at k
    cases i with
    | zero =>
      rw [s.first (Nat.le_of_lt l)] at k
      exact completed_shorter d p k
    | succ i =>
      obtain ⟨z,f,r⟩ := special_front l v i
      change z.depth = (cell a s.e).depth at r
      exact Complete.below_old_head p d f (.inl (by dsimp;omega)) k

theorem output_lt (h : 0 < a.length) (d : check a = .done) (w : readable a n)
    (k : Complete (rawFS a n) u) : Less u a := by
  simp only [rawFS] at k
  split at k
  · exact completed_shorter d (by omega) k
  · rename_i e
    split at k
    · exact special_less h d (readable_scope w) (by simpa using e) k
    · exact ordinary_less h d w (by simpa using (show ¬(cell a (a.length-1)).column from by assumption)) k

theorem Next.decreases (e : Next a n b) : Less b a := by
  obtain ⟨⟨v,w⟩,x,k,rfl⟩ := e
  have d : 0 < (normalize a).length := by
    rw [length_normalize]
    cases a with
    | nil => contradiction
    | cons => simp
  exact normal_key_lt (output_lt d (inspect_done _) w k)

theorem step_decreases (e : Step b a) : Less b a := by
  obtain ⟨_,t⟩ := e
  exact t.decreases

theorem localLaw : LocalLaw := intro_localLaw (fun _ => step_decreases)

theorem standard_order_of_termination (t : AllSeeds) :
    WellFounded prior ∧ ∀ a b : Term, prior a b ∨ a = b ∨ prior b a :=
  ⟨standard_wellFounded localLaw t,path_total localLaw⟩

end BLBMS
