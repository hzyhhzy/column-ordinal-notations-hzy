import Return

namespace ZWr
variable {D N : Nat} {α : Env} {X : Col} {p : Option Nat}

theorem correct_clip (ok : Correct D N X α) (n : Nat) (le : n≤X.h) :
    Correct D N (.mk n X.tab) α :=
  ⟨lower ok.legal n le,ok.row,ok.mark⟩

theorem correct_add (ok : Correct D N X α) (yes : Sound D N X α)
    (law : Legal D N (add X p)) : ∃ β, Correct D N (add X p) β := by
  let x := X.tab.length
  let Y := add X p
  let β : Env := fun k i => if i=x then value D N α x k else α k i
  have same : Agree X.tab.length α β :=
    fun _ _ lt => (if_neg (Nat.ne_of_lt lt)).symm
  have s : Keeps X.tab Y.tab := .cat _ _
  have pos : Y.tab.row x=birth X p := tbl_add _ _
  have len : Y.tab.length=x+1 := by simp [Y,add,x]
  refine ⟨β,law,?_,?_⟩
  · intro j jt
    change j<Y.tab.length at jt
    by_cases lt : j<x
    · rw [s.prior _ lt]
      exact (ok.row _ lt).extend (ok.legal.shape _ lt).map s same
    have eq : j=x := by omega
    subst j
    rw [pos]
    suffices test : Pass D (profile D N) X.tab α (birth X p) from
      test.extend (Keeps.refl _).map s same
    exact ⟨yes.good,yes.mid,fun i n h _ => ⟨rfl,yes.high i n h⟩⟩
  · intro k j nat lev kd
    by_cases lt : j<x
    · exact keep_mark ok s same lt nat lev kd
    have jt : j<Y.tab.length := nat.1
    have eq : j=x := by omega
    subst j
    change (if x=x then value D N α x k else α k x)=_
    rw [if_pos rfl]
    exact value_local _ _ _ same

theorem high_good (ok : Correct D N X α) (high : 2<X.h)
    (smaller : ∀ (Y : Col) (β : Env), Y.h<X.h → Correct D N Y β → Sound D N Y β) :
    Acc Child X := by
  have all : ∀ j, ∃ β, Correct D N (branch X j) β := by
    intro j
    induction j with
    | zero => exact ⟨_,correct_clip ok _ (Nat.sub_le _ _)⟩
    | succ j ih =>
      obtain ⟨β,r⟩ := ih
      have yes := smaller _ _ (by simp;omega) r
      have law := legal_branch ok.legal high (j+1)
      rw [branch_more] at law ⊢
      exact correct_add r yes law
  constructor
  intro Z ch
  cases ch with
  | grow _ n =>
    obtain ⟨β,r⟩ := all n
    exact (smaller _ _ (by simp;omega) r).good
  | one eq => omega
  | ret eq _ => omega

/-- Two nested inductions, on height and at height 2 on the position.
The top predicate at a native slot is an explicit finite expansion. -/
theorem sound (d : 3≤D) (ok : Correct D N X α) : Sound D N X α := by
  suffices s : ∀ h (Y : Col) (β : Env), Y.h=h → Correct D N Y β → Sound D N Y β
    from s _ _ _ rfl ok
  intro h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    intro Z γ zh v
    apply sound_of_correct v
    intro Y η yz w
    by_cases high : 2<Y.h
    · exact high_good w high (fun T _ ty ok' => ih _ (by omega) T _ rfl ok')
    by_cases two : Y.h=2
    · exact two_good d two w
    constructor
    intro T ch
    cases ch <;> omega

/-- The exceptional first batch is finite. For its j-th column, at most
j top-grade native positions are needed. -/
theorem initial (d : 3≤D) (j) (b : j≤N) :
    ∃ β, Correct D N (branch (seed (D+1)) j) β := by
  induction j with
  | zero => exact ⟨_,correct_seed D N D (Nat.le_refl _)⟩
  | succ j ih =>
    obtain ⟨β,r⟩ := ih (by omega)
    have good := sound d r
    rw [branch_more]
    have big : 2<(seed (D+1)).h := by simp [seed];omega
    have cut := cut_ok big (legal_seed (D+1) 0 (D+1) (Nat.le_refl _)) j
    exact correct_add r good (legal_add r.legal (by simp [seed];omega)
      (by simp [seed];omega) cut)

theorem child_accessible (h : Nat) : Acc Child (seed h) :=
  (sound (D:=h+3) (N:=0) (by omega) (correct_seed _ _ _ (by omega))).good

theorem child_fixed_batch (d : 3≤D) (j) (b : j≤N) :
    Acc Child (branch (seed (D+1)) j) := by
  obtain ⟨β,c⟩ := initial d _ b
  exact (sound d c).good

end ZWr
