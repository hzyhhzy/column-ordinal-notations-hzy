import CantorCounts

/-!
The precise domain of the segment representation. Nonincreasing lists of
generated single summands are exactly the generated finite expressions.
The condition is read from the *last* summand towards the first in Lean.
-/
namespace WBMC
open WBM Relation

def Atom (b : Tape) : Prop := Standard (.data [b])

def Under (b a : Tape) : Prop := Walk (.data [b]) (.data [a])

def Normal : Stack → Prop
  | [] => True
  | b::u => Atom b ∧ Normal u ∧ ∀ t ∈ u, Under b t

theorem Normal.repeated {u b} (ok : Normal u) (g : Atom b)
    (h : ∀ t ∈ u, Under b t) (k) : Normal (List.replicate k b ++ u) := by
  induction k with
  | zero => exact ok
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    refine ⟨g,ih,?_⟩
    intro t e
    rcases List.mem_append.mp e with m|m
    · obtain rfl := (List.mem_replicate.mp m).2
      exact Walk.refl
    · exact h t m

theorem pieces_group (a n) :
    ∃ k b, pieces a n=List.replicate k b ∧ Under b a := by
  cases a with
  | nil => exact ⟨0,[],rfl,Walk.refl⟩
  | cons c t =>
    rw [pieces]
    split
    · exact ⟨n+1,t,rfl,Walk.step ⟨by simp [zero],0,(cut_zero ..).symm⟩ .refl⟩
    · rename_i e
      exact ⟨1,_,rfl,Walk.step ⟨by simp [zero],n,(inner_cut e [] n).symm⟩ .refl⟩

def InOrder : Term → Prop
  | .top => True
  | .data u => Normal u

theorem InOrder.child {a} (h : InOrder a) (n) : InOrder (FS a n) := by
  cases a with
  | top =>
    have gi : Standard (seed n) := Walk.step ⟨by simp [zero],n,rfl⟩ .refl
    match n with
    | 0 => trivial
    | 1 => exact ⟨gi,trivial,by simp⟩
    | _+2 => exact ⟨gi,trivial,by simp⟩
  | data w =>
    cases w with
    | nil => exact h
    | cons a u =>
      obtain ⟨g,ok,small⟩ := h
      obtain ⟨k,b,eq,p⟩ := pieces_group a n
      rw [FS,eq]
      exact ok.repeated (b:=b) (Walk.join p g) (fun t e => Walk.join p (small t e)) _

theorem InOrder.reaches {a b} (h : InOrder a) (p : Walk b a) : InOrder b := by
  induction p with
  | refl => exact h
  | step e _ ih =>
    obtain ⟨_,n,rfl⟩ := e
    exact ih (h.child n)

theorem in_order {w} (s : Standard (.data w)) : Normal w :=
  InOrder.reaches (a:=.top) trivial s

theorem Walk.before {a b c} (h : Walk a b) (e : TransGen Edge b c) :
    TransGen Edge a c := by
  rcases h.strict with rfl|p
  · exact e
  · exact TransGen.trans p e

theorem first_step {a b} (p : TransGen Edge b a) :
    ∃ t, Edge t a ∧ Walk b t := by
  cases p with
  | single e => exact ⟨_,e,.refl⟩
  | tail q e => exact ⟨_,e,.of_lt q⟩

theorem Atom.larger {a} (h : Atom a) :
    ∃ b, Atom b ∧ TransGen Edge (.data [a]) (.data [b]) := by
  rcases generated.mp h with e|lt
  · contradiction
  obtain ⟨_,⟨_,n,rfl⟩,p⟩ := first_step lt
  have e : TransGen Edge (seed n) (seed (n+2)) :=
    .tail (.single (next_seed _)) (next_seed _)
  exact ⟨triangle (n+1) 1,Walk.step ⟨by simp [zero],n+2,rfl⟩ .refl,p.before e⟩

theorem Walk.safe {x y} (p : Walk y x) (h : Acc Edge x) : Acc Edge y := by
  induction p with
  | refl => exact h
  | step e _ ih => exact ih (h.inv e)

theorem Atom.safe {a} (h : Atom a) : Acc Edge (.data [a]) := Walk.safe h exact_top

/-- Before the leftmost summand can change, it must stand alone. -/
theorem leftmost {a b x y} (p : Walk y x) (endAt : y=.data [b]) :
    ∀ u, x=.data (u++[a]) → Under b a := by
  induction p with
  | refl =>
    subst_vars
    intro u eq
    cases u with
    | nil => simp at eq; subst b; exact Walk.refl
    | cons t u => simp at eq
  | @step x y _ e p ih =>
    rintro u rfl
    cases u with
    | nil => subst_vars; exact Walk.step e p
    | cons t u =>
      obtain ⟨_,n,rfl⟩ := e
      exact ih endAt (pieces t n++u) (by simp [FS,List.append_assoc])

theorem last_copy (n) (t : Tape) :
    List.replicate (n+1) t = List.replicate n t ++ [t] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ,List.cons_append] using congrArg (t::·) ih

theorem no_block_at_zero {b} (p : Walk (.data [b]) zero) : False := by
  cases p with
  | step e _ => exact e.1 rfl

theorem later_single {c t} (h : Ready (c::t)) (normal : ¬whole c t) (n) :
    TransGen Edge (FS (.data [c::t]) n) (FS (.data [c::t]) (n+1)) := by
  rcases (choose (a:=.data [c::t]) (by simp [zero]) (Nat.le_succ n)).strict with eq|lt
  · rw [inner_cut normal,inner_cut normal] at eq
    obtain ⟨pos,rows,_⟩ := internal_plan h
    let P : Plan := ⟨c,t,pos,h.1,rows⟩
    rw [onPlan P n,onPlan P (n+1)] at eq
    have e : P.output n=P.output (n+1) := (List.cons.inj (Term.data.inj eq)).1
    have len := congrArg List.length e
    simp only [Plan.output,Plan.len,Nat.succ_mul] at len
    have := P.width_pos
    omega
  · exact lt

/-- A single block strictly below a larger single block can occur
    there with any positive finite multiplicity. -/
theorem many_aux {x} (safe : Acc Edge x) :
    ∀ a b n, x=.data [a] → Ready a → TransGen Edge (.data [b]) x →
      Walk (.data (List.replicate (n+1) b)) x := by
  induction safe with
  | intro x _ ih =>
    rintro a b n rfl r lt
    obtain ⟨_,⟨nz,j,rfl⟩,p⟩ := first_step lt
    cases a with
    | nil => exact False.elim (no_block_at_zero p)
    | cons c t =>
      by_cases w : whole c t
      · rw [whole_cut w,List.append_nil,last_copy] at p
        have under : Under b t := leftmost p rfl _ rfl
        rcases Walk.strict under with eq|e
        · have bt := (List.cons.inj (Term.data.inj eq)).1
          subst b
          exact Walk.step ⟨nz,n,by rw [whole_cut w,List.append_nil]⟩ .refl
        · have g : Edge (.data [t]) (.data [c::t]) := ⟨nz,0,(cut_zero ..).symm⟩
          exact .step g (ih _ g _ b n rfl r.tail e)
      · have z := p.before (later_single r w j)
        rw [inner_cut w [] (j+1)] at z
        have g : Edge (.data [calculate (c::t) (j+1)]) (.data [c::t]) :=
          ⟨nz,j+1,(inner_cut w _ _).symm⟩
        have rg : Ready (calculate (c::t) (j+1)) :=
          pieces_ready r (j+1) _ (by rw [pieces,if_neg w]; simp)
        exact .step g (ih _ g _ b n rfl rg z)

theorem many {a b} (s : Atom a) (h : TransGen Edge (.data [b]) (.data [a])) (n) :
    Walk (.data (List.replicate (n+1) b)) (.data [a]) :=
  many_aux s.safe a b n rfl (Standard.valid s a (by simp)) h

def framed (u : Stack) : Term → Term
  | .top => .top
  | .data v => .data (v++u)

theorem Walk.frame {x y} (p : Walk y x) (n : x≠.top) (u : Stack) :
    Walk (framed u y) (framed u x) := by
  induction p with
  | refl => exact .refl
  | @step x y z e _ ih =>
    obtain ⟨nz,i,rfl⟩ := e
    cases x with
    | top => contradiction
    | data v =>
      cases v with
      | nil => contradiction
      | cons a v =>
        have e : Edge (framed u (FS (.data (a::v)) i)) (framed u (.data (a::v))) :=
          ⟨by simp [framed,zero],i,by simp [framed,FS,List.append_assoc]⟩
        exact .step e (ih (by simp [FS]))

theorem Normal.realize {a u} (h : Normal (a::u)) (n) :
    Standard (.data (List.replicate (n+1) a ++ u)) := by
  induction u generalizing a n with
  | nil =>
    rw [List.append_nil]
    obtain ⟨b,g,p⟩ := Atom.larger h.1
    exact (many g p n).join g
  | cons t u ih =>
    have g : Normal (t::u) := h.2.1
    have p : Under a t := h.2.2 t (by simp)
    rcases Walk.strict p with e|e
    · have eq := (List.cons.inj (Term.data.inj e)).1
      subst t
      have v := ih g (n+1)
      rw [last_copy,List.append_assoc,List.singleton_append] at v
      exact v
    · have v := ih g 1
      have q := (many g.1 e n).frame (by simp) (t::u)
      exact q.join v

theorem normal_iff (w : Stack) : Standard (.data w) ↔ Normal w := by
  refine ⟨in_order,?_⟩
  intro h
  cases w with
  | nil => exact Walk.step ⟨by simp [zero],0,rfl⟩ .refl
  | cons b u => exact h.realize 0

theorem under_iff {a b} (ha : Atom a) (hb : Atom b) :
    Under b a ↔ word b < word a ∨ word b=word a := by
  let f : Notation := ⟨.data [b],hb⟩
  let g : Notation := ⟨.data [a],ha⟩
  constructor
  · intro p
    rcases Walk.strict p with e|e
    · exact .inr (congrArg word (List.cons.inj (Term.data.inj e)).1)
    · exact .inl ((compare_digits f g).mp e)
  · rintro (lt | eq)
    · exact .of_lt ((compare_digits f g).mpr lt)
    · have e : f=g := display_injective (by simp [display,f,g,counts,eq])
      have p : f.val=g.val := congrArg Subtype.val e
      change Walk f.val g.val
      rw [p]; exact .refl

end WBMC
