import Std

/-!
An explicit large well-order, in Lean's own foundations. Its cofinality
below a last point exceeds an arbitrary given index type I. The application
uses finite-diagram terms for I. No library of cardinal arithmetic is needed.
-/
namespace Columns
namespace Labels
universe u
variable {I : Type u}

inductive Tree (I : Type u) : Type u
  | zero
  | join (children : I → Tree I)

namespace Tree
def under : Tree I → Tree I → Prop
  | zero,_ => True
  | join _,zero => ∀ _ : I, False
  | join f, join g => ∀ i, ∃ j, under (f i) (g j)

def before (x : Tree I) : Tree I → Prop
  | zero => False
  | join g => ∃ i, under x (g i)

theorem under_join {f : I → Tree I} {b} :
    under (join f) b ↔ ∀ i, before (f i) b := by
  cases b <;> simp [under,before]

theorem self (x : Tree I) : under x x := by
  induction x with
  | zero => trivial
  | join f ih =>
    apply under_join.mpr
    exact fun i => ⟨i,ih i⟩

theorem trans {x y z : Tree I} (h : under x y) (e : under y z) : under x z := by
  induction x generalizing y z with
  | zero => trivial
  | join f ih =>
    apply under_join.mpr
    intro i
    cases y with
    | zero => exact False.elim (under_join.mp h i)
    | join g =>
      obtain ⟨j,ij⟩ := under_join.mp h i
      cases z with
      | zero => exact False.elim (under_join.mp e j)
      | join r =>
        obtain ⟨k,jk⟩ := under_join.mp e j
        exact ⟨k,ih i ij jk⟩

theorem sub_lt {x y z : Tree I} (h : under x y) (e : before y z) : before x z := by
  cases z with
  | zero => exact False.elim e
  | join f =>
    obtain ⟨i,hi⟩ := e
    exact ⟨i,trans h hi⟩

theorem lt_sub {x y z : Tree I} (h : before x y) (e : under y z) : before x z := by
  cases y with
  | zero => exact False.elim h
  | join g =>
    obtain ⟨i,hi⟩ := h
    exact sub_lt hi (under_join.mp e i)

theorem under_of_before {x y : Tree I} (h : before x y) : under x y := by
  induction x generalizing y with
  | zero => trivial
  | join f ih =>
    apply under_join.mpr
    intro i
    exact sub_lt (ih i (show before (f i) (join f) from ⟨i,self _⟩)) h

theorem asym {x : Tree I} : ¬ before x x := by
  induction x with
  | zero => exact fun h => h
  | join f ih =>
    rintro ⟨i,h⟩
    exact ih i (under_join.mp h i)

theorem compare {x y : Tree I} (h : ¬ before y x) : under x y := by
  classical
  induction x generalizing y with
  | zero => trivial
  | join f ih =>
    apply under_join.mpr
    intro i
    have hi : ¬ under y (f i) := fun a => h ⟨i,a⟩
    cases y with
    | zero => exact False.elim (hi trivial)
    | join g =>
      apply Classical.byContradiction
      intro no
      apply hi
      apply under_join.mpr
      intro j
      apply Classical.byContradiction
      intro no'
      exact no ⟨j,ih i no'⟩

theorem bounded (x : Tree I) : ∀ y, under y x → Acc before y := by
  induction x with
  | zero =>
    intro y h
    exact Acc.intro _ (fun _ e => False.elim (lt_sub e h))
  | join f ih =>
    intro y h
    constructor
    intro z hz
    obtain ⟨i,zi⟩ := lt_sub hz h
    exact ih i z zi

theorem wf : WellFounded (@before I) := ⟨fun x => bounded x x (self x)⟩
end Tree

structure O (I : Type u) where
  nodes : Tree I → Prop
  cut : (∃ x, nodes = (fun t => Tree.before t x)) ∨ nodes = (fun _ => True)

namespace O

def point (x : Tree I) : O I := ⟨_,.inl ⟨x,rfl⟩⟩
def last : O I := ⟨_,.inr rfl⟩
instance : Inhabited (O I) := ⟨last⟩
instance : LT (O I) := ⟨fun a b => ∃ x, b.nodes x ∧ ¬a.nodes x⟩

theorem ext {a b : O I} (e : a.nodes = b.nodes) : a=b := by
  cases a; cases b; congr

theorem cases_label (a : O I) : (∃ t, a = point t) ∨ a=last := by
  rcases a.cut with ⟨t,e⟩|e
  · exact .inl ⟨t, ext e⟩
  · exact .inr (ext e)

theorem irrefl (a : O I) : ¬ a<a := by
  rintro ⟨_,p,np⟩
  exact np p

theorem le_last (a : O I) : ¬ last < a := by
  rintro ⟨_,_,e⟩
  exact e trivial

theorem mem_point {x : Tree I} {b : O I} : point x < b ↔ b.nodes x := by
  constructor
  · rintro ⟨y,yb,yn⟩
    rcases cases_label b with ⟨t,rfl⟩ | rfl
    · exact Tree.sub_lt (Tree.compare yn) yb
    · trivial
  · exact fun h => ⟨x,h,Tree.asym⟩

theorem proper {a b : O I} (h : a<b) {x} (mem : a.nodes x) : b.nodes x := by
  rcases cases_label a with ⟨u,rfl⟩ | rfl
  · have hu := mem_point.mp h
    rcases cases_label b with ⟨v,rfl⟩ | rfl
    · exact Tree.lt_sub mem (Tree.under_of_before hu)
    · trivial
  · exact False.elim (le_last _ h)

theorem trans {a b c : O I} (h : a<b) (f : b<c) : a<c := by
  obtain ⟨x,xb,na⟩ := h
  exact ⟨x,proper f xb,na⟩

theorem asym {a b : O I} (h : a<b) : ¬b<a := fun e => irrefl a (trans h e)

theorem tri (a b : O I) : a<b ∨ a=b ∨ b<a := by
  classical
  by_cases h : a<b
  · exact .inl h
  by_cases e : b<a
  · exact .inr (.inr e)
  apply Or.inr; apply Or.inl; apply ext
  funext t; apply propext
  exact ⟨fun p => Classical.byContradiction (fun np => e ⟨t,p,np⟩),
         fun p => Classical.byContradiction (fun np => h ⟨t,p,np⟩)⟩

theorem point_acc (x : Tree I) : Acc (· < ·) (point x) := by
  induction x using Tree.wf.induction with
  | h x ih =>
    constructor
    intro a ax
    rcases cases_label a with ⟨y,rfl⟩ | rfl
    · exact ih y (mem_point.mp ax)
    · exact False.elim (le_last _ ax)

theorem wf : WellFounded (fun a b : O I => a<b) := by
  constructor
  intro a
  rcases cases_label a with ⟨t,rfl⟩ | rfl
  · exact point_acc _
  · constructor
    intro a h
    rcases cases_label a with ⟨t,rfl⟩ | rfl
    · exact point_acc _
    · exact False.elim (le_last _ h)

theorem first (P : O I → Prop) (some : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b : O I, b<a → ¬P b := by
  classical
  obtain ⟨a,h⟩ := some
  induction a using wf.induction with
  | h a ih =>
    by_cases e : ∃ b : O I, b<a ∧ P b
    · obtain ⟨b,lt,p⟩ := e
      exact ih b lt p
    · exact ⟨a,h,fun b lt p => e ⟨b,lt,p⟩⟩

theorem omitted (f : I → O I) : ∃ a, ∀ i, f i ≠ a := by
  classical
  have rep : ∀ i, ∃ t, f i = point t ∨ f i = last := by
    intro i
    rcases cases_label (f i) with ⟨t,e⟩ | e
    · exact ⟨t,.inl e⟩
    · exact ⟨Tree.zero,.inr e⟩
  let g := fun i => Classical.choose (rep i)
  refine ⟨point (Tree.join g), ?_⟩
  intro i e
  have below : point (g i) < point (Tree.join g) := mem_point.mpr ⟨i,Tree.self _⟩
  rcases Classical.choose_spec (rep i) with he | he
  · rw [← show f i=point (g i) from he,e] at below
    exact irrefl _ below
  · have eq : last = point (Tree.join g) := he.symm.trans e
    have lt : point (Tree.join g) < last := mem_point.mpr trivial
    rw [eq] at lt
    exact irrefl _ lt

end O
end Labels
end Columns
