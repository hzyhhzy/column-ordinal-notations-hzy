import ExactSeeds

/-! The concrete fundamental sequences. An empty tape still has the
    implicit first empty column. Zero is the separate word of length zero. -/
namespace WBM
open WBM.Control Relation
noncomputable section
open Classical

def calculate : Tape → Nat → Tape
  | [] => fun _ => []
  | x::t =>
    if h : 0<x.d ∧ Left (x::t) ∧ x.parents≠[] then
      Plan.output ⟨x,t,h.1,h.2.1,h.2.2⟩
    else fun _ => t

theorem onPlan (P : Plan) (n) : calculate (P.a::P.t) n=P.output n := by
  rw [calculate,dif_pos ⟨P.pos,P.ok,P.someRow⟩]

theorem open_high (d n) :
    calculate (triangle (d+2) 1) n=triangle (d+1) n :=
  (onPlan (rootPlan (d+1)) n).trans (outputs_triangle d n)
theorem open_low (n) : calculate (triangle 1 1) n=flats n :=
  (onPlan (rootPlan 0) n).trans (outputs_flat n)

theorem cut_zero (x : Cell) (t) : calculate (x::t) 0=t := by
  rw [calculate]
  split
  · rw [Plan.output,Nat.zero_mul,Plan.build]; rfl
  · rfl

theorem index_mono (w : Tape) {i j : Nat} (le : i≤j) :
    Front (calculate w i) (calculate w j) := by
  cases w with
  | nil => exact .self _
  | cons x t =>
    rw [calculate]
    split
    · exact Plan.longer _ le
    · exact .self _

theorem single (x : Cell) (t) (h : Left (x::t)) (n) :
    Move (calculate (x::t) n) (x::t) := by
  rw [calculate]
  split
  · exact Plan.allowed _ n
  · exact .delete h.1

def Next (b a : Tape) := Left a ∧ a≠[] ∧ ∃ n, b=calculate a n

theorem exact_policy : Policy Next := by
  constructor
  · rintro a b ⟨ok,nonempty,n,rfl⟩
    cases a with
    | nil => contradiction
    | cons x t => exact single _ _ ok _
  · intro x t ok
    exact ⟨ok,by simp,0,(cut_zero x t).symm⟩
  · rintro a b c ⟨_,_,i,rfl⟩ ⟨_,_,j,rfl⟩
    rcases Nat.le_total i j with le|le
    · exact .inl (index_mono a le)
    · exact .inr (index_mono a le)

theorem exact_nested : Nested Next :=
  seed_nested (fun d n => ⟨tri_left _ _,by simp [triangle],n,(open_high d n).symm⟩)

abbrev Words := Generated Next

theorem linear_words (a b : Words) : Before a b ∨ a=b ∨ Before b a :=
  exact_policy.trichotomy exact_nested a b

theorem wf_words : WellFounded (@Before Next) := exact_policy.ordered

def FS : Term → Nat → Term
  | .zero, _ => .zero
  | .top, n => seed n
  | .data [], _ => .zero
  | .data (x::t), n => .data (calculate (x::t) n)

def Legal : Term → Prop
  | .top => True
  | .zero => False
  | .data t => Left t

def Edge (b a : Term) := Legal a ∧ ∃ n, b=FS a n

theorem exact_sub : Subrelation Edge Expand := by
  rintro b a ⟨ok,n,rfl⟩
  cases a with
  | top => exact .start n
  | zero => contradiction
  | data t =>
    cases t with
    | nil => exact .endWord
    | cons x t => exact .replace (single x t ok n)

theorem exact_top : Acc Edge .top := Subrelation.accessible exact_sub top_acc

inductive Standard : Term → Prop
  | top : Standard .top
  | zero : Standard .zero
  | word {t d} (p : Path Next t (triangle (d+1) 1)) : Standard (.data t)

theorem Standard.ok {a} (h : Standard a) (nonzero : a≠.zero) : Legal a := by
  cases h with
  | top => trivial
  | zero => contradiction
  | word p => exact exact_policy.keeps_left p (tri_left _ _)

theorem Standard.child {a} (h : Standard a) (n) : Standard (FS a n) := by
  cases h with
  | top =>
    match n with
    | 0 => exact .zero
    | 1 => exact .word (d:=0) (.step (exact_policy.cut (tri_left 1 1)) .refl)
    | k+2 => exact .word .refl
  | zero => exact .zero
  | @word t d p =>
    cases t with
    | nil => exact .zero
    | cons x t =>
      exact .word (d:=d) ((Path.step (a:=x::t) (R:=Next)
        ⟨exact_policy.keeps_left p (tri_left _ _),by simp,n,rfl⟩ .refl).join p)

theorem lifted {a b} (path : TransGen Next b a) : TransGen Edge (.data b) (.data a) := by
  have edge : ∀ {v w}, Next v w → Edge (.data v) (.data w) := by
    rintro v w ⟨ok,ne,n,rfl⟩
    cases w with
    | nil => contradiction
    | cons x t => exact ⟨ok,n,rfl⟩
  induction path with
  | single h => exact .single (edge h)
  | tail _ h ih => exact .tail ih (edge h)

theorem Standard.from_top {a} (h : Standard a) : a=.top ∨ TransGen Edge a .top := by
  cases h with
  | top => exact .inl rfl
  | zero => exact .inr (.single ⟨trivial,0,rfl⟩)
  | @word t d p =>
    have s : Edge (.data (triangle (d+1) 1)) .top := ⟨trivial,d+2,rfl⟩
    right
    rcases p.strict with rfl|q
    · exact .single s
    · exact .tail (lifted q) s

theorem Standard.of_reachable {a b} (p : TransGen Edge b a) (h : Standard a) :
    Standard b := by
  induction p with
  | single e =>
    obtain ⟨_,n,rfl⟩ := e
    exact h.child n
  | tail _ e ih =>
    obtain ⟨_,n,rfl⟩ := e
    exact ih (h.child n)

theorem generated {a} : Standard a ↔ a=.top ∨ TransGen Edge a .top :=
  ⟨Standard.from_top,fun h => h.elim (fun e => e.symm ▸ Standard.top)
    (fun p => Standard.of_reachable p .top)⟩

theorem zero_below {t} (h : Left t) : TransGen Edge .zero (.data t) := by
  induction t with
  | nil => exact .single ⟨trivial,0,rfl⟩
  | cons x t ih =>
    exact .tail (ih h.1) ⟨h,0,by simp [FS,cut_zero]⟩

abbrev Notation := {a : Term // Standard a}
def Lt (b a : Notation) := TransGen Edge b.val a.val

theorem wellFounded : WellFounded Lt := by
  constructor
  intro a
  have h : Acc (TransGen Edge) a.val := by
    rcases a.property.from_top with eq|e
    · rw [eq]; exact exact_top.transGen
    · exact exact_top.transGen.inv e
  exact InvImage.accAux (r:=TransGen Edge) (fun x : Notation => x.val) h a rfl

theorem compare_any {a b} (ha : Standard a) (hb : Standard b) :
    TransGen Edge a b ∨ a=b ∨ TransGen Edge b a := by
  cases ha with
  | top => exact .inr ((hb.from_top).imp_left Eq.symm)
  | zero =>
    cases hb with
    | zero => exact .inr (.inl rfl)
    | top => exact .inl (.single ⟨trivial,0,rfl⟩)
    | word p => exact .inl (zero_below (exact_policy.keeps_left p (tri_left _ _)))
  | @word t d p =>
    cases hb with
    | top =>
      rcases (Standard.word p).from_top with e|e
      · contradiction
      · exact .inl e
    | zero => exact .inr (.inr (zero_below (exact_policy.keeps_left p (tri_left _ _))))
    | @word w k q =>
      rcases linear_words ⟨t,d,p⟩ ⟨w,k,q⟩ with e|e|e
      · exact .inl (lifted e)
      · exact .inr (.inl (congrArg (fun a : Words => Term.data a.val) e))
      · exact .inr (.inr (lifted e))

theorem trichotomy (a b : Notation) : Lt a b ∨ a=b ∨ Lt b a := by
  rcases compare_any a.property b.property with e|e|e
  · exact .inl e
  · exact .inr (.inl (Subtype.ext e))
  · exact .inr (.inr e)

theorem transitive {a b c} (x : Lt a b) (y : Lt b c) : Lt a c := by
  unfold Lt at *
  exact TransGen.trans x y

theorem strict_well_order :
    WellFounded Lt ∧ (∀ a b c, Lt a b → Lt b c → Lt a c) ∧
      (∀ a b, Lt a b ∨ a=b ∨ Lt b a) :=
  ⟨wellFounded,fun _ _ _ => transitive,trichotomy⟩

end
end WBM
