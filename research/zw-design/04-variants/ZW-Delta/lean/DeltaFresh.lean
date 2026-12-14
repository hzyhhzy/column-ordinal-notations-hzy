import DeltaParse

/- A fresh terminal low column, except the seed 2, can be followed by
   another low step using itself as the base.  It can also be repeated.
   Freshness means absence from the earlier columns and their stored data. -/
namespace ZWDelta

inductive FreeOf (X : Col) : Col → Prop where
  | unit : FreeOf X .one
  | cell {l z p w} (ne : Col.cell l z p w ≠ X)
         (base : FreeOf X p) (refs : ∀ t ∈ w, FreeOf X t) :
         FreeOf X (.cell l z p w)

def ClearDeps (X : Col) : Col → Prop
  | .one => True
  | .cell _ _ p w => FreeOf X p ∧ ∀ t ∈ w, FreeOf X t

variable {X y : Col} {z : ZWr.Col} {p : Col} {w a b : Word} {s : Feed}

theorem FreeOf.clear (ok : FreeOf X y) : ClearDeps X y := by
  cases ok with
  | unit => trivial
  | cell _ h t => exact ⟨h,t⟩

theorem FreeOf.avoids (ok : FreeOf (.cell true z p w) y) :
    y ≠ .cell true z p w := by
  cases ok with
  | unit => simp
  | cell ne _ _ => exact ne

theorem FreeOf.references (ok : FreeOf X y) : ∀ t ∈ y.refs, FreeOf X t := by
  cases ok with
  | unit => simp [Col.refs]
  | cell _ _ h => exact h

def ExtFeed (z : ZWr.Col) (p : Col) (w : Word) (s : Feed) :=
  let x := Col.cell true z p w
  ∀ j, (∀ i, i < j → FreeOf x (s i)) →
    ClearDeps x (s j) ∧
    (s j = x → s (j+1) = nextLow z x w)

theorem free_ext (h : ∀ j, FreeOf (.cell true z p w) (s j)) : ExtFeed z p w s :=
  fun j _ => ⟨(h j).clear,fun e => False.elim ((h j).avoids e)⟩

theorem shifted_ext (h : ExtFeed z p w s) (h0 : FreeOf (.cell true z p w) (s 0)) :
    ExtFeed z p w (shift s) := by
  intro j clean
  apply h (j+1)
  rintro (_ | i) hi
  · exact h0
  · exact clean i (by omega)

theorem chain_ext (v : ZWr.Col) {q : Col} {u : Word}
    (base : FreeOf (.cell true z p w) q) (all : ∀ t ∈ u, FreeOf (.cell true z p w) t) :
    ExtFeed z p w (fromThree v q u) := by
  intro j clean
  constructor
  · cases j with
    | zero => exact ⟨base,all⟩
    | succ j =>
      rw [fromThree,nextLow]
      split
      · exact ⟨clean j (by omega),by simp⟩
      · exact ⟨clean j (by omega),all⟩
  · intro eq
    rw [fromThree,eq]
    cases j with
    | zero =>
      simp only [fromThree] at eq
      cases eq; rfl
    | succ j =>
      rw [fromThree,nextLow] at eq
      split at eq
      · rename_i h
        cases eq
        simp [nextLow,h]
      · cases eq; rfl

theorem clean_supply (h : ClearDeps (.cell true z p w) y) :
    ExtFeed z p w (supply y) := by
  let x := Col.cell true z p w
  cases y with
  | one => exact free_ext (fun _ => .unit)
  | cell l v q u =>
    obtain ⟨base,refs⟩ := h
    cases l
    · simp only [supply]
      split
      · apply free_ext
        intro j
        induction j with
        | zero => exact .cell (by simp) base refs
        | succ j ih =>
          rw [series]
          apply FreeOf.cell (by simp) base
          intro t ht
          rcases List.mem_append.mp ht with a|a
          · exact ih.references t a
          · rwa [List.mem_singleton.mp a]
      · split
        · exact chain_ext v base refs
        · exact free_ext (fun _ => base)
    · apply free_ext
      intro j
      simp only [supply]
      split
      · exact base
      · rename_i r er
        have src : FreeOf x (u[r]?.getD .one) := by
          by_cases lt : r < u.length
          · simpa [lt] using refs _ (List.getElem_mem lt)
          · simp [Nat.le_of_not_gt lt, FreeOf.unit]
        unfold deliver
        dsimp only
        split
        · have all : ∀ t ∈ (u[r]?.getD .one).refs ++ u, FreeOf x t := by
            intro t ht
            exact (List.mem_append.mp ht).elim (src.references t) (refs t)
          generalize j / (v.tab.length + 1) = k
          induction k with
          | zero => exact .cell (by simp) base all
          | succ k ih => exact .cell (by simp) ih all
        · exact src

theorem top_ext (ne : Col.cell true z p w ≠ top 1) : ExtFeed z p w top := by
  apply free_ext
  rintro (_ | _ | i)
  · exact .unit
  · exact .cell (Ne.symm ne) .unit (by simp)
  · exact .cell (by simp) .unit (by simp)

theorem Reads.extend_low (ok : Reads s b) (e : b=a++[.cell true z p w])
    (no : ∀ t ∈ a, FreeOf (.cell true z p w) t) (g : ExtFeed z p w s) :
    Reads s (a++[.cell true z p w,nextLow z (.cell true z p w) w]) := by
  induction ok generalizing a with
  | stop => simp at e
  | down big _ ih =>
    exact .down big (ih e no (clean_supply (g 0 (by simp)).1))
  | @next s b _ ih =>
    cases a with
    | nil =>
      have h := (List.cons.inj e).1
      have k := (g 0 (by simp)).2 h
      rw [List.nil_append,← k,← h]
      exact .next (.next .stop)
    | cons t a =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      exact .next (ih eq (fun u hu => no u (by simp [hu]))
        (shifted_ext g (no _ (by simp))))

theorem fresh_extend (st : Standard (a++[.cell true z p w]))
    (ne : Col.cell true z p w ≠ top 1)
    (no : ∀ t ∈ a, FreeOf (.cell true z p w) t) :
    Standard (a++[.cell true z p w,nextLow z (.cell true z p w) w]) :=
  standard_iff.mpr (st.reads.extend_low rfl no (top_ext ne))

theorem repeat_base {x : Col} (ok : Standard (a++[x,.cell true z x w])) :
    Standard (a++[x,x]) := by
  let y := Col.cell true z x w
  have s1 : Standard ((a++[x])++[y]) := by
    rw [List.append_assoc]; exact ok
  have s2 := s1.expand 1
  rw [fs_last,write] at s2
  have eq : width y = z.tab.length+1 := rfl
  rw [Nat.one_mul,eq,part] at s2
  have hd : supply y 0 = x := by simp [supply,y]
  rw [hd] at s2
  have e : Standard ((a++[x])++[x]) :=
    Standard.truncate (b:=part (shift (supply y)) z.tab.length)
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using s2)
  rw [List.append_assoc] at e
  exact e

theorem fresh_double (st : Standard (a++[.cell true z p w]))
    (ne : Col.cell true z p w ≠ top 1)
    (no : ∀ t ∈ a, FreeOf (.cell true z p w) t) :
    Standard (a++[.cell true z p w,.cell true z p w]) := by
  have t := fresh_extend st ne no
  rw [nextLow] at t
  split at t <;> exact repeat_base t

theorem seed_double : Standard [top 0,top 1,top 1] := by
  exact (Standard.seed 3).expand 1

theorem const_part (x : Col) (n) (same : ∀ i, s i=x) :
    part s n = List.replicate n x := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [part,List.replicate_succ,same 0,ih (s:=shift s) (fun i => same (i+1))]

theorem empty_iter (v : Word) (x : Col) (n : Nat) :
    fs (v++[.cell true (ZWr.seed 2) x []]) n = v ++ List.replicate n x := by
  let t := Col.cell true (ZWr.seed 2) x []
  have wt : width t=1 := rfl
  change fs (v++[t]) n = _
  rw [fs_last,write,wt,Nat.mul_one,const_part x]
  intro j
  have e : (ZWr.seed 2).tab.length = 0 := rfl
  simp [t,supply,e,Nat.mod_one]

theorem fresh_repeat (st : Standard (a++[.cell true z p w]))
    (ne : Col.cell true z p w ≠ top 1)
    (no : ∀ t ∈ a, FreeOf (.cell true z p w) t)
    (gone : discard z = true) (n : Nat) :
    let x := Col.cell true z p w
    fs ((a++[x])++[nextLow z x w]) n = (a++[x])++List.replicate n x ∧
    Standard ((a++[x])++List.replicate n x) := by
  let x := Col.cell true z p w
  have ready : Standard ((a++[x])++[nextLow z x w]) := by
    rw [List.append_assoc]; exact fresh_extend st ne no
  have eq : fs ((a++[x])++[nextLow z x w]) n = (a++[x])++List.replicate n x := by
    simp only [nextLow,gone,if_true,empty_iter]
  exact ⟨eq,eq ▸ ready.expand n⟩

theorem omega_multiples (n : Nat) :
    fs (fs (S 3) 2) n = [top 0,top 1,top 1] ++ List.replicate n (top 1) := by
  exact empty_iter [top 0,top 1,top 1] (top 1) n

theorem fresh_digits (st : Standard (a++[.cell true z p w]))
    (ne : Col.cell true z p w ≠ top 1)
    (no : ∀ t ∈ a, FreeOf (.cell true z p w) t) :
    let x := Col.cell true z p w
    ∃ b c, Standard b ∧ Standard c ∧
      digits b = digits (a++[x]) ++ [x.h] ∧
      digits c = digits (a++[x]) ++ [x.h+1] := by
  let x := Col.cell true z p w
  exact ⟨a++[x,x], a++[x,nextLow z x w], fresh_double st ne no,
    fresh_extend st ne no, by simp [digits,x], by simp [digits,x]⟩

end ZWDelta
