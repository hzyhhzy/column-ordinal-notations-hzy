import Counts

namespace WBM
open Relation

theorem Plan.first_digit (P : Plan) : ∃ c, (P.build 1).w = c::P.t ∧
    digit P.t c+1=digit P.t P.a := by
  have off : P.offset 0<P.L.span := by simpa [Plan.offset] using P.L.positive
  have w := P.first_weight
  have pos := P.pos
  rw [Plan.build,Plan.build,Plan.write,dif_pos off,Plan.ordinary]
  split
  · refine ⟨_,rfl,?_⟩
    change P.a.d-1+weigh (scores P.a.d P.t) 0 (P.copyList 0) + 1 =
      P.a.d-1+weigh (scores P.a.d P.t) 0 P.a.parents
    omega
  · rename_i no
    have emp : P.copyList 0=[] := by
      have e : ¬ P.copyList 0≠[] := fun h => no ⟨rfl,.inr h⟩
      exact Classical.byContradiction e
    rw [if_pos emp]
    rw [emp,weigh] at w
    split
    · rename_i d
      refine ⟨_,rfl,?_⟩
      change 1+1=P.a.d-1+weigh (scores P.a.d P.t) 0 P.a.parents
      omega
    · rename_i d
      refine ⟨_,rfl,?_⟩
      have zero : P.block 0=0 := by simp [Plan.block]
      simp only [digit,Plan.downCell,zero,Plan.beginAt,Cursor.mark,
        List.replicate_succ,List.replicate_zero]
      change P.a.d-1-1 + weigh (scores (P.a.d-1) P.t) 0 [0] + 1 =
        P.a.d-1+weigh (scores P.a.d P.t) 0 P.a.parents
      rw [weigh,score_zero,weigh]
      omega

theorem Front.digit_prefix {t w} (h : Front t w) :
    ∃ l, digits w=digits t++l := by
  obtain ⟨v,rfl⟩ := h
  induction v with
  | nil => exact ⟨[],by simp⟩
  | cons c v ih =>
    obtain ⟨l,e⟩ := ih
    exact ⟨l++[digit (v++t) c],by simp [digits,e]⟩

theorem common {l r : List Nat} (p) (lt : l<r) : p++l<p++r := by
  induction p with
  | nil => exact lt
  | cons x p ih => exact List.Lex.cons ih

theorem chop (x : Cell) (t) : digits t < digits (x::t) := by
  rw [digits]
  simpa using common (digits t) (List.nil_lt_cons (digit t x) [])

theorem Plan.falls (P : Plan) (n) : digits (P.output n)<digits (P.a::P.t) := by
  cases n with
  | zero =>
    rw [Plan.output,Nat.zero_mul,Plan.build]
    exact chop _ _
  | succ n =>
    obtain ⟨c,e,h⟩ := P.first_digit
    have keep : Front (P.build 1).w (P.output (n+1)) :=
      P.extends_by (Nat.mul_pos (Nat.zero_lt_succ _) P.width_pos)
    rw [e] at keep
    obtain ⟨l,eq⟩ := keep.digit_prefix
    rw [eq,digits,digits,List.append_assoc]
    exact common _ (List.Lex.rel (show digit P.t c < digit P.t P.a by omega))

theorem decrease_counts (x : Cell) (t n) :
    digits (calculate (x::t) n) < digits (x::t) := by
  rw [calculate]
  split
  · exact Plan.falls _ n
  · exact chop _ _

def display : Term → Option (List Nat)
  | .top => none
  | .zero => some []
  | .data t => some (digits t)

def lex : Option (List Nat) → Option (List Nat) → Prop
  | none, _ => False
  | some _, none => True
  | some l, some r => l<r

theorem lex_irrefl (x) : ¬lex x x := by
  cases x with
  | none => exact id
  | some l => exact List.lex_irrefl Nat.lt_irrefl l

theorem lex_trans {x y z} (h : lex x y) (e : lex y z) : lex x z := by
  cases x <;> cases y <;> cases z <;> simp only [lex] at *
  all_goals first | contradiction | trivial | exact List.lt_trans h e

theorem edge_lex {a b} (e : Edge b a) : lex (display b) (display a) := by
  obtain ⟨ok,n,rfl⟩ := e
  cases a with
  | zero => contradiction
  | top => cases n with
    | zero => trivial
    | succ n => cases n <;> trivial
  | data t =>
    cases t with
    | nil => exact List.nil_lt_cons _ _
    | cons x t => exact decrease_counts x t n

theorem lt_lex {a b : Notation} (h : Lt a b) : lex (display a.val) (display b.val) := by
  suffices ∀ x y, TransGen Edge x y → lex (display x) (display y) from this _ _ h
  intro x y path
  induction path with
  | single e => exact edge_lex e
  | tail _ e ih => exact lex_trans ih (edge_lex e)

theorem compare_digits (a b : Notation) :
    Lt a b ↔ lex (display a.val) (display b.val) := by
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
    WellFounded (fun a b : Notation => lex (display a.val) (display b.val)) :=
  Subrelation.wf (fun {_ _} => (compare_digits _ _).mpr) wellFounded

end WBM
