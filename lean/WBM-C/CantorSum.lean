import CantorNormal

/-! Normalized concatenation. The first component in memory is the
rightmost addend, so smaller final addends are removed from the head. -/
namespace WBMC
open WBM

def keep (b : Tape) : Stack → Stack
  | [] => []
  | a::u => if word a < word b then keep b u else a::u

def add (u : Stack) : Stack → Stack
  | [] => u
  | [a] => a::keep a u
  | b::c::v => b::add u (c::v)

theorem Normal.mem {u} (h : Normal u) {a} (e : a ∈ u) : Atom a := by
  induction u with
  | nil => cases e
  | cons c u ih =>
    rcases List.mem_cons.mp e with rfl|inTail
    · exact h.1
    · exact ih h.2.1 inTail

theorem keep_correct {b u} (s : Atom b) (h : Normal u) :
    Normal (keep b u) ∧ ∀ a ∈ keep b u, Under b a := by
  induction u with
  | nil => exact ⟨trivial,fun _ x => by cases x⟩
  | cons a u ih =>
    rw [keep]
    split
    · exact ih h.2.1
    · rename_i ge
      have p : Under b a := by
        rcases trichotomy ⟨.data [b],s⟩ ⟨.data [a],h.1⟩ with lt|eq|lt
        · exact .of_lt lt
        · have e : Term.data [b]=.data [a] := congrArg Subtype.val eq
          have eq' := (List.cons.inj (Term.data.inj e)).1
          subst b; exact Walk.refl
        · exact False.elim (ge (lt_lex lt))
      refine ⟨h,?_⟩
      intro c e
      rcases List.mem_cons.mp e with rfl|m
      · exact p
      · exact Walk.join p (h.2.2 c m)

/-- A nonempty right operand remains at the right, unmodified. -/
theorem sum_normal_aux {u v a} (l : Normal u) (r : Normal (a::v)) :
    ∃ w, add u (a::v) = a::w ∧ Normal (a::w) := by
  induction v generalizing a with
  | nil =>
    obtain ⟨h,e⟩ := keep_correct r.1 l
    exact ⟨_,rfl,r.1,h,e⟩
  | cons b v ih =>
    obtain ⟨w,eq,ok⟩ := ih r.2.1
    have ab := r.2.2 b (by simp)
    refine ⟨b::w,by rw [add,eq],r.1,ok,?_⟩
    intro t m
    rcases List.mem_cons.mp m with e|e
    · subst t; exact ab
    · exact Walk.join ab (ok.2.2 t e)

theorem sum_standard {u v} (l : Standard (.data u)) (r : Standard (.data v)) :
    Standard (.data (add u v)) := by
  cases v with
  | nil => exact l
  | cons a v =>
    obtain ⟨w,h,p⟩ := sum_normal_aux (in_order l) (in_order r)
    rw [h]
    exact (normal_iff _).mpr p

/-- Every summand encountered in WBM-C can be read in the original
    WBM, keeping exactly the same cells, addresses and control wires. -/
def Shared : Term → Prop
  | .top => True
  | .data w => ∀ t ∈ w, WBM.Standard (.data t)

theorem Shared.child {a} (p : Shared a) (n) : Shared (FS a n) := by
  cases a with
  | top =>
    match n with
    | 0 => intro t e; cases e
    | 1 =>
      intro t e
      obtain rfl := List.mem_singleton.mp e
      exact WBM.Standard.child .top 1
    | k+2 =>
      intro t e
      obtain rfl := List.mem_singleton.mp e
      exact WBM.Standard.child .top (k+2)
  | data w =>
    cases w with
    | nil => exact p
    | cons b u =>
      intro t e
      rcases List.mem_append.mp e with g|m
      · have orig := p b (by simp)
        cases b with
        | nil => cases g
        | cons c b =>
          rw [pieces] at g
          split at g
          · obtain rfl := (List.mem_replicate.mp g).2
            simpa only [WBM.FS,WBM.cut_zero] using orig.child 0
          · obtain rfl := List.mem_singleton.mp g
            exact orig.child n
      · exact p t (List.mem_cons_of_mem _ m)

theorem Shared.reaches {a b} (h : Shared a) (p : Walk b a) : Shared b := by
  induction p with
  | refl => exact h
  | step e _ ih =>
    obtain ⟨_,n,rfl⟩ := e
    exact ih (h.child n)

theorem summand_in_wbm {w} (s : Standard (.data w)) {b} (h : b ∈ w) :
    WBM.Standard (.data b) :=
  Shared.reaches (a:=.top) trivial s b h

end WBMC
