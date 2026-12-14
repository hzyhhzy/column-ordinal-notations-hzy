import Types
/-! A finite expansion for the top grade. A new wire allowed to call a
top predicate must do so at an index strictly below the present cut. -/
namespace ZWr
variable {T X Y : Col} {α β : Env} {D N i : Nat} {Q R : Family D}

theorem Tail.change (E : Ext D N T Y i D) (q : ∀ j, j<i → Q j=R j)
    (ok : Tail D Q T Y α) : Tail D R T Y α := by
  intro x xt xy
  have pass := ok x xt xy
  refine ⟨pass.good,pass.mid,?_⟩
  intro j nj hi alive
  let y := (Y.tab.row x).f j
  have lt : y<T.tab.length := Nat.lt_of_not_le
    (fun ge => E.fresh y ge alive.1 alive)
  have high : T.tab.grade y=D := by
    rw [← E.keep.grade lt]
    exact ((E.legal.shape _ xy).map.grade nj.1).trans hi
  have yi : y<i := by
    have scope := E.scope x xt xy j nj.1
    change y<i ∨ (y<T.tab.length ∧ T.tab.grade y<D) ∨ T.tab.length≤y at scope
    omega
  rw [← q _ yi]
  exact pass.high j nj hi alive

def topTest (D N i : Nat) (Q : Family D) : Value (D-3) :=
  fun T z => ∀ (Y : Col) (η : Env), Ext D N T Y i D →
    pack T η (D-3)=z → Tail D Q T Y η → Acc Child Y

/-- First j predicates, computed in increasing order. -/
def stage (D N : Nat) : Nat → Family D
  | 0 => fun _ _ _ => False
  | k+1 => fun i => if i=k then topTest D N k (stage D N k) else stage D N k i

def profile (D N : Nat) := stage D N N

theorem stage_fixed {a b : Nat} (h : i<a) (u : a≤b) :
    stage D N b i = stage D N a i := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases eq : a=k+1
    · rw [eq]
    have le : a ≤ k := by omega
    simp only [stage,if_neg (show i≠k by omega),ih le]

theorem profile_at (D) (lt : i<N) :
    profile D N i = topTest D N i (profile D N) := by
  have stable : ∀ j, j<i → stage D N i j = profile D N j :=
    fun _ h => (stage_fixed h (Nat.le_of_lt lt)).symm
  have eq : profile D N i = topTest D N i (stage D N i) := by
    unfold profile
    rw [stage_fixed (Nat.lt_succ_self i) lt,stage]
    simp
  rw [eq]
  funext T z
  apply propext
  constructor
  · intro h Y η ext same tail
    exact h Y η ext same (Tail.change ext (fun j jt => (stable j jt).symm) tail)
  · intro h Y η ext same tail
    exact h Y η ext same (Tail.change ext stable tail)

/-- Middle values use only the prefix and the given lower types. -/
def value (D N : Nat) (α : Env) (i k : Nat) : Value k :=
  fun T z => ∀ (Y : Col) (η : Env), Ext D N T Y i (k+3) →
    Agree i α η → pack T η k=z → Tail D (profile D N) T Y η → Acc Child Y

theorem value_local (D N k) (a : Agree i α β) :
    value D N α i k = value D N β i k := by
  funext T z
  apply propext
  constructor
  · intro h Y η ext ag
    exact h Y η ext (fun l j ji => (a l j ji).trans (ag l j ji))
  · intro h Y η ext ag
    exact h Y η ext (fun l j ji => (a l j ji).symm.trans (ag l j ji))

structure Correct (D N : Nat) (T : Col) (α : Env) : Prop where
  legal : Legal D N T
  row : ∀ i, i<T.tab.length → Pass D (profile D N) T.tab α (T.tab.row i)
  mark : ∀ k i, Native T.tab i → T.tab.grade i=k+3 → k+3<D →
      α k i=value D N α i k

structure Sound (D N : Nat) (T : Col) (α : Env) : Prop where
  good : Acc Child T
  mid : ∀ k i, Native T.tab i → T.tab.grade i=k+3 → k+3<D →
    α k i T (pack T α k)
  high : ∀ i, Native T.tab i → T.tab.grade i=D →
    profile D N i T (pack T α (D-3))

theorem correct_seed (D N h) (le : h≤D) : Correct D N (seed h) blank :=
  ⟨legal_seed _ _ _ le,by simp [seed],by simp [seed,Native]⟩

end ZWr
