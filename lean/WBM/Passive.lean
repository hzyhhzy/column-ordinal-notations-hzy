import Matrix

namespace Columns
open Labels

/-- Build several blocks before discarding the virtual tip, allowing
    even the pivot and row to change between insertions. -/
inductive Copies (x : Nat) (E : Edges) : Nat → Edges → Prop
  | none : Copies x E x E
  | snoc {y F p r G} (init : Copies x E y F) (step : Insert p y r F G) :
      Copies x E (shift p y y) G

theorem Copies.paint {x E f y F} (step : Copies x E y F) (a : Painted (x+1) E f) :
    ∃ g, Painted (y+1) F g ∧ g y = f x := by
  induction step with
  | none => exact ⟨_,a,rfl⟩
  | snoc _ step ih =>
    obtain ⟨g,b,eq⟩ := ih
    obtain ⟨k,c,t⟩ := step.paint b
    exact ⟨k,c,t.trans eq⟩

structure Board where
  width : Nat
  edges : Edges

def Passive (small big : Board) :=
  ∃ x y F, big.width = x+1 ∧ Copies x big.edges y F ∧ small.width ≤ y ∧
    ∀ i r v, i<small.width → small.edges i r v → F i r v

theorem passive_empty {A : Board} (e : A.width = 0) : Acc Passive A := by
  constructor
  rintro B ⟨x,_,_,eq,_⟩
  omega

theorem passive_bound (b : Label) :
    ∀ (A : Board) (x : Nat) (f : Points),
      A.width=x+1 → Painted (x+1) A.edges f → f x = b → Acc Passive A := by
  induction b using O.wf.induction with
  | h b ih =>
    intro A x f ax p eq
    constructor
    rintro B ⟨x',y,F,eq',copies,bound,sub⟩
    have xx : x'=x := by omega
    subst x'
    obtain ⟨k,h,top⟩ := copies.paint p
    by_cases z : B.width=0
    · exact passive_empty z
    let j := B.width-1
    have zj : B.width=j+1 := by unfold j; omega
    have lt : k j < b := by
      rw [← eq,← top]
      exact h.rise j y (by omega) (by omega)
    apply ih _ lt B j k zj _ rfl
    constructor
    · intro i r v iB e
      exact h.left i r v (by omega) (sub i r v (by omega) e)
    · intro i l il lB
      exact h.rise i l il (by omega)
    · intro i r v iB e
      exact h.carries i r v (by omega) (sub i r v (by omega) e)

/-- Arbitrary finite left-pointing rows. In particular no generation
    hypothesis from a two-column seed is necessary. -/
theorem passive_accessible (A : Board) (bounded : Bounded A.width A.edges) :
    Acc Passive A := by
  by_cases z : A.width=0
  · exact passive_empty z
  obtain ⟨f,p⟩ := paint bounded
  have e : A.width = A.width-1+1 := by omega
  exact passive_bound _ A _ f e (e ▸ p) rfl

end Columns
