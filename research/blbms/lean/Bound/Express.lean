import Bound.Nodes
import ZThree.ArithMacros
/-! First-order definability over coded finite data. Arbitrary number
quantifiers are allowed. All evidence below consists of formulas,
without an appeal to induction over the numbers of a model. -/
namespace BLBMS.Logic
open GapStudy.ThreeSort.Local.Arith
open Encodable
open scoped Classical
noncomputable section
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {P Q : X → Prop} {U : X → Y → Prop} {f g : X → Y} {Γ : Context}


abbrev Predicate := ∀ A : World, A.N → Prop

def Defined (R : Predicate) :=
  ∀ ⦃Γ : Context⦄ ⦃x : Value Γ⦄, GapStudy.ThreeSort.Local.Arith.Term Γ x → Def Γ (fun A w => R A (x A w))

def Present (P : X → Prop) := ∃ R : Predicate, Defined R ∧
  ∀ x : X, R genuine (encode x) ↔ P x

def total (X : Type) [Primcodable X] [Inhabited X] (n : ℕ) : X := (decode n).getD default

theorem total_pr (X : Type) [Primcodable X] [Inhabited X] : Primrec (total X) :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

@[simp] theorem total_encode [Inhabited X] (x : X) : total X (encode x)=x := by
  simp only [total,encodek,Option.getD_some]

def toN (f : X → Y) (n : ℕ) : ℕ :=
  ((decode (α:=X) n).map (fun x => encode (f x))).getD 0

theorem toN_pr (v : Primrec f) : Primrec (toN f) :=
  Primrec.option_getD.comp ((Primrec.option_map₁ (Primrec.encode.comp v)).comp Primrec.decode)
    (Primrec.const _)

@[simp] theorem toN_encode (f : X → Y) (x : X) : toN f (encode x)=encode (f x) := by
  simp [toN]

theorem stdpair (x : X) (y : Y) :
    genuine.raw.pair (encode x) (encode y) = encode (x,y) := rfl

namespace Present

def atom (p : Present P) := p.choose

theorem defn (p : Present P) : Defined p.atom := p.choose_spec.1

@[simp] theorem std (p : Present P) (x : X) : p.atom genuine (encode x) ↔ P x :=
  p.choose_spec.2 x

theorem iff (p : Present P) (e : ∀ x, P x ↔ Q x) : Present Q := by
  rwa [←funext (fun x => propext (e x))]

theorem pre {Q' : Y → Prop} (p : Present Q') (u : Primrec f) :
    Present (fun x => Q' (f x)) := by
  let F := lift (toN_pr u).to_comp
  exact ⟨fun A x => p.atom A (F A x),
    fun _ _ h => p.defn (lift_def _ h),fun x => by simp [F]⟩

theorem equal (u : Primrec f) (v : Primrec g) : Present (fun x => f x=g x) := by
  refine ⟨fun A z => lift (toN_pr u).to_comp A z=lift (toN_pr v).to_comp A z,
    fun _ _ h => (lift_def _ h).eq (lift_def _ h),?_⟩
  intro x
  simp only [eval_lift,toN_encode]
  exact encode_injective.eq_iff

theorem pr (p : PrimrecPred P) : Present P := by
  exact (equal p.decide (Primrec.const true)).iff fun _ => decide_eq_true_iff

theorem neg (p : Present P) : Present fun x => ¬P x :=
  ⟨fun A x => ¬p.atom A x,fun _ _ h => (p.defn h).neg,fun x => not_congr (p.std x)⟩

theorem both (p : Present P) (q : Present Q) : Present fun x => P x ∧ Q x :=
  ⟨fun A x => p.atom A x ∧ q.atom A x,fun _ _ h => (p.defn h).and (q.defn h),
    fun x => and_congr (p.std x) (q.std x)⟩

theorem either (p : Present P) (q : Present Q) : Present fun x => P x ∨ Q x :=
  ⟨fun A x => p.atom A x ∨ q.atom A x,fun _ _ h => (p.defn h).or (q.defn h),
    fun x => or_congr (p.std x) (q.std x)⟩

theorem implies (p : Present P) (q : Present Q) : Present fun x => P x → Q x :=
  ⟨fun A x => p.atom A x → q.atom A x,fun _ _ h => (p.defn h).imp (q.defn h),
    fun x => imp_congr (p.std x) (q.std x)⟩

theorem equiv (p : Present P) (q : Present Q) : Present fun x => P x ↔ Q x :=
  ⟨fun A x => p.atom A x ↔ q.atom A x,fun _ _ h => (p.defn h).iff (q.defn h),
    fun x => iff_congr (p.std x) (q.std x)⟩

theorem some [Inhabited Y] (p : Present (fun z : X × Y => U z.1 z.2)) :
    Present (fun x => ∃ y, U x y) := by
  let k := Primrec.encode.comp (total_pr Y)
  refine ⟨fun A i => ∃ j, p.atom A (A.raw.pair i (lift k.to_comp A j)),?_,?_⟩
  · intro Γ i h
    apply ex
    intro Δ π v y t
    exact p.defn ((h.comp v).pair (lift_def _ t.term))
  intro x
  simp only [eval_lift]
  change (∃ j, p.atom genuine (encode (x,total Y j))) ↔ _
  simp only [std]
  exact ⟨fun ⟨_,h⟩ => ⟨_,h⟩,fun ⟨y,t⟩ => ⟨encode y,by simpa using t⟩⟩

theorem every [Inhabited Y] (p : Present (fun z : X × Y => U z.1 z.2)) :
    Present (fun x => ∀ y, U x y) :=
  (some (U:=fun x y => ¬U x y) p.neg).neg.iff fun _ => by simp

end Present
#print axioms Present.some

end
end BLBMS.Logic
