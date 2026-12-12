import CantorOrder

/-! The offset d-1 belongs only to the first nonempty column of
    each summand. All other entries use the unshifted matrix weight. -/
namespace WBMC
open WBM Relation

def entry (t : Tape) (c : Cell) :=
  match t with
  | [] => WBM.digit [] c
  | _::_ => weigh (scores c.d t) 0 c.parents

def word : Tape → List Nat
  | [] => [1]
  | x::t => word t ++ [entry t x]

def counts : Stack → List Nat
  | [] => []
  | b::u => counts u ++ word b

def display : Term → Option (List Nat)
  | .top => none
  | .data u => some (counts u)

theorem counts_append (v u : Stack) : counts (v++u) = counts u ++ counts v := by
  induction v with
  | nil => simp [counts]
  | cons b v ih => simp [counts,ih,List.append_assoc]

theorem word_prefix {t w} (h : Front t w) : ∃ l, word w=word t++l := by
  obtain ⟨v,rfl⟩ := h
  induction v with
  | nil => exact ⟨[],by simp⟩
  | cons c v ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨l++[entry (v++t) c],by simp [word,e]⟩

theorem starts (t : Tape) : ∃ l, word t=1::l := by
  obtain ⟨l,e⟩ := word_prefix (show Front [] t from ⟨t,by simp⟩)
  exact ⟨l,e⟩

theorem first_entry (d : Nat) : word (triangle (d+1) 1) = [1,d+2] := by
  change [1] ++ [d+1-1 + weigh (scores (d+1) []) 0 [0]] = _
  simp [weigh]

theorem triangle_first (d n) :
    ∃ l, word (triangle (d+1) (n+1)) = (1::(d+2)::l) := by
  have h : Front (triangle (d+1) 1) (triangle (d+1) (n+1)) := by
    induction n with
    | zero => exact .self _
    | succ n ih => exact ih.more _
  obtain ⟨l,e⟩ := word_prefix h
  rw [first_entry] at e
  exact ⟨l,e⟩

theorem weight_repeat (t) (b : Tape) (n) :
    ∃ l, counts (List.replicate (n+2) b ++ t) = counts t ++ word b ++ 1::l := by
  induction n with
  | zero =>
    obtain ⟨l,e⟩ := starts b
    exact ⟨l,by simp [List.replicate_succ,counts,e]⟩
  | succ n ih =>
    obtain ⟨l,e⟩ := ih
    rw [List.replicate_succ,List.cons_append,counts,e]
    exact ⟨l++word b,by simp [List.append_assoc]⟩

theorem first_inner (P : Plan) (h : Solid P.a.d (P.a::P.t))
    (tail : P.t≠[]) (cut : P.a.parents≠[0]) (n : Nat) :
    ∃ a l, word (P.output (n+1)) = word P.t ++ a::l ∧ a+1=entry P.t P.a := by
  have off : P.offset 0<P.L.span := by simpa [Plan.offset] using P.L.positive
  have f : P.front 0 := ⟨rfl,.inr (solid_copy P h cut off)⟩
  let c := WBM.seam P.a (P.copyList 0)
  have e : (P.build 1).w = c::P.t := by
    rw [Plan.build,Plan.write,dif_pos off,Plan.ordinary,if_pos f]; rfl
  have p : Front (P.build 1).w (P.output (n+1)) :=
    P.extends_by (Nat.mul_pos (Nat.zero_lt_succ n) P.width_pos)
  rw [e] at p
  obtain ⟨l,eq⟩ := word_prefix p
  refine ⟨entry P.t c,l,by rw [eq,word,List.append_assoc]; rfl,?_⟩
  have plain : ∀ x, entry P.t x = weigh (scores x.d P.t) 0 x.parents := by
    intro x
    unfold entry
    split
    · contradiction
    · rfl
  rw [plain,plain]
  exact P.first_weight

/-- The position formerly occupied by the tip receives precisely one
    less. This includes both copies of genuine summands and colour drops. -/
theorem first_digit {x t} (h : Ready (x::t)) (n) :
    ∃ a l, counts (pieces (x::t) (n+1)) = word t ++ a::l ∧ a+1=entry t x := by
  rw [pieces]
  split
  · rename_i w
    obtain ⟨l,e⟩ := weight_repeat [] t n
    refine ⟨1,l,by simpa [counts] using e,?_⟩
    have hp := w.1
    cases t with
    | nil =>
      have hx : x.d=1 := w.2.resolve_left (fun f => f rfl)
      simp [entry,digit,hx,hp,weigh]
    | cons y t => simp [entry,hp,weigh]
  · rename_i normal
    rw [counts,counts,List.nil_append]
    by_cases empty : t=[]
    · subst t
      obtain ⟨k,e⟩ := h.one
      cases k with
      | zero =>
        rw [triangle,triangle] at e
        have he := (List.cons.inj e).1
        subst x
        exact False.elim (normal ⟨rfl,.inr rfl⟩)
      | succ k =>
        have a := congrArg word e
        rw [first_entry,word,word] at a
        have v : entry [] x=k+1+2 := by simpa using a
        rw [e,WBM.open_high]
        obtain ⟨l,f⟩ := triangle_first k n
        exact ⟨k+2,l,f,by omega⟩
    · obtain ⟨pos,rows,good⟩ := internal_plan h
      let P : Plan := ⟨x,t,pos,h.1,rows⟩
      rw [onPlan P (n+1)]
      exact first_inner P good empty (fun p => normal ⟨p,.inl empty⟩) n

theorem nonempty_falls {x t} (h : Ready (x::t)) (n u) :
    counts (pieces (x::t) n ++ u)<counts ((x::t)::u) := by
  cases n with
  | zero =>
    have e : pieces (x::t) 0 = [t] := by
      rw [pieces]; split
      · rfl
      · rw [WBM.cut_zero]
    rw [e,List.singleton_append,counts,counts,word]
    exact common _ (by simpa using common (word t) (List.nil_lt_cons (entry t x) []))
  | succ n =>
    obtain ⟨a,l,e,dec⟩ := first_digit h n
    rw [counts_append,e,counts,word]
    exact common _ (common _ (List.Lex.rel (show a<entry t x by omega)))

theorem edge_lex {a b} (h : Valid a) (e : Edge b a) :
    WBM.lex (display b) (display a) := by
  obtain ⟨nz,n,rfl⟩ := e
  cases a with
  | top =>
    match n with
    | 0 => trivial
    | 1 => trivial
    | _+2 => trivial
  | data s =>
    cases s with
    | nil => exact False.elim (nz rfl)
    | cons b u =>
      cases b with
      | nil =>
        change counts u<counts u++[1]
        simpa using common (counts u) (List.nil_lt_cons 1 [])
      | cons x t => exact nonempty_falls (h _ (by simp)) n u

theorem path_lex {a b} (p : TransGen Edge b a) (h : Valid a) :
    WBM.lex (display b) (display a) := by
  induction p with
  | single e => exact edge_lex h e
  | tail _ e ih => exact lex_trans (ih (h.reaches (.step e .refl))) (edge_lex h e)

theorem lt_lex {a b : Notation} (h : Lt a b) : WBM.lex (display a.val) (display b.val) :=
  path_lex h b.property.valid

theorem compare_digits (a b : Notation) :
    Lt a b ↔ WBM.lex (display a.val) (display b.val) := by
  refine ⟨lt_lex,fun h => ?_⟩
  rcases trichotomy a b with w|rfl|w
  · exact w
  · exact False.elim (lex_irrefl _ h)
  · exact False.elim (lex_irrefl _ (lex_trans h (lt_lex w)))

theorem display_injective {a b : Notation} (h : display a.val=display b.val) : a=b := by
  rcases trichotomy a b with w|h|w
  · have e := lt_lex w
    rw [h] at e
    exact False.elim (lex_irrefl _ e)
  · exact h
  · have e := lt_lex w
    rw [h] at e
    exact False.elim (lex_irrefl _ e)

theorem digit_wellFounded :
    WellFounded (fun a b : Notation => WBM.lex (display a.val) (display b.val)) :=
  Subrelation.wf (fun {_ _} => (compare_digits _ _).mpr) wellFounded

end WBMC
