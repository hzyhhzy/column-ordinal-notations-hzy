import Bound.Presentation
import OneYTruth.ACA.Enumeration

/-! Arithmetic definitions. The covered script must be reachable *from*
the displayed graph, which itself need not be a standard term. -/
namespace BLBMS.Number
open Encodable OneY.PairPTO OneY.PairPTO.ACA
open scoped Classical

theorem standard_lt : standard (indexOf index) = lt := by
  rw [standard_index]
  funext x y
  apply propext
  change (∃ k, 1 ∈ Nat.Partrec.Code.evaln k index (Nat.pair x y)) ↔ _
  rw [← Nat.Partrec.Code.evaln_complete,show index.eval _ = _ from program_exists.choose_spec.2 x y]
  by_cases p : lt x y <;> simp [p]

def word (x : ℕ) := (decode (α:=Graph) x).getD []
@[simp] theorem word_encode (a : Graph) : word (encode a) = a := by
  unfold word
  rw [Encodable.encodek]
  rfl

theorem word_pr : Primrec word :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def under (q x : ℕ) := encode (word x) = x ∧ Reach (word x) (state q)
def initial (n x : ℕ) := encode (start n) = x
def edge (x y : ℕ) := encode (word x) = x ∧ encode (word y) = y ∧ Move (word y) (word x)

theorem edge_iff (a : Graph) (y : ℕ) :
    edge (encode a) y ↔ ∃ b, Move b a ∧ encode b = y := by
  simp only [edge,word_encode,true_and]
  constructor
  · exact fun ⟨e,h⟩ => ⟨_,h,e⟩
  rintro ⟨b,h,rfl⟩
  simp [h]

theorem under_iff (q : ℕ) (a : Graph) :
    under q (encode a) ↔ Reach a (state q) := by
  simp only [under,word_encode,true_and]

theorem under_back {j x y : ℕ} (m : edge x y) (u : under j y) : under j x :=
  ⟨m.1,.more m.2.2 u.2⟩

theorem search {P : ℕ × ℕ → ℕ → Prop}
    (p : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => P z.1 z.2)) :
    REPred (fun z : ℕ × ℕ => ∃ i, P z i) := by
  have f : Partrec (fun z : ℕ × ℕ =>
      Nat.rfind fun i => Part.some (decide (P z i))) :=
    Partrec.rfind p.computablePred.decide.partrec
  apply f.dom_re.of_eq
  intro z
  constructor
  · intro h
    obtain ⟨i,hi,_⟩ := Nat.rfind_dom.mp h
    exact ⟨i,of_decide_eq_true (Part.mem_some_iff.mp hi).symm⟩
  rintro ⟨i,h⟩
  exact Nat.rfind_dom.mpr ⟨i,Part.mem_some_iff.mpr (decide_eq_true h).symm,fun _ => trivial⟩

theorem under_re : REPred (fun z : ℕ × ℕ => under z.1 z.2) := by
  let p := fun (z : ℕ × ℕ) (i : ℕ) =>
    encode (word z.2) = z.2 ∧
      (readScript i).2.foldl advance (word z.2) = state z.1
  have x := Primrec.fst.comp (Primrec.fst (α:=ℕ × ℕ) (β:=ℕ))
  have y := Primrec.snd.comp (Primrec.fst (α:=ℕ × ℕ) (β:=ℕ))
  have f := PR.fold (Primrec.snd.comp (script_pr.comp
    (Primrec.snd (α:=ℕ × ℕ) (β:=ℕ)))) (word_pr.comp y) PR.advance_pr
  have h : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => p z.1 z.2) :=
    (Primrec.eq.comp (Primrec.encode.comp (word_pr.comp y)) y).and
      (Primrec.eq.comp f (state_pr.comp x))
  apply (search (P:=p) h).of_eq
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨i,w,e⟩
    refine ⟨w,?_⟩
    rw [← e]
    exact fold_reach _ _
  rintro ⟨w,r⟩
  obtain ⟨l,e⟩ := r.fold
  refine ⟨encode ((0,l) : Script),w,?_⟩
  have t : readScript (encode ((0,l) : Script)) = (0,l) := by
    unfold readScript
    rw [encodek]
    rfl
  change (readScript _).2.foldl advance (word y) = state x
  rw [t]
  exact e

theorem edge_re : REPred (fun z : ℕ × ℕ => edge z.1 z.2) := by
  let p := fun (z : ℕ × ℕ) (i : ℕ) =>
    encode (word z.1) = z.1 ∧ encode (word z.2) = z.2 ∧
      perform (word z.1) i.unpair = some (word z.2)
  have x := Primrec.fst.comp (Primrec.fst (α:=ℕ × ℕ) (β:=ℕ))
  have y := Primrec.snd.comp (Primrec.fst (α:=ℕ × ℕ) (β:=ℕ))
  have a := word_pr.comp x
  have b := word_pr.comp y
  have h : PrimrecPred (fun z : (ℕ × ℕ) × ℕ => p z.1 z.2) :=
    (Primrec.eq.comp (Primrec.encode.comp a) x).and
      ((Primrec.eq.comp (Primrec.encode.comp b) y).and
        (Primrec.eq.comp (PR.perform_pr.comp a (Primrec.unpair.comp Primrec.snd))
          (Primrec.option_some.comp b)))
  apply (search (P:=p) h).of_eq
  rintro ⟨x,y⟩
  simp only [edge,p,perform_iff]
  constructor
  · rintro ⟨i,u,v,t⟩
    exact ⟨u,v,_,t⟩
  rintro ⟨u,v,⟨i,j⟩,h⟩
  exact ⟨Nat.pair i j,u,v,by simpa using h⟩

theorem initial_re : REPred (fun z : ℕ × ℕ => initial z.1 z.2) :=
  (Primrec.eq.comp (Primrec.encode.comp (PR.start_pr.comp Primrec.fst))
    Primrec.snd).computablePred.to_re

noncomputable def underIndex := (standard_names under under_re).choose
noncomputable def edgeIndex := (standard_names edge edge_re).choose
noncomputable def initIndex := (standard_names initial initial_re).choose

theorem std_under : standard underIndex = under := (standard_names _ under_re).choose_spec
theorem std_edge : standard edgeIndex = edge := (standard_names _ edge_re).choose_spec
theorem std_init : standard initIndex = initial := (standard_names _ initial_re).choose_spec

theorem base_cover (i : ℕ) : ∃ n x, initial n x ∧ under i x := by
  obtain ⟨n,h⟩ := state_mem i
  exact ⟨n,_,rfl,(under_iff _ _).mpr h⟩

theorem proper {x q : ℕ} (p : under q x) (l : state q ≠ word x) :
    ∃ y, edge x y ∧ under q y := by
  obtain ⟨w,h⟩ := p
  generalize e : word x = a at h
  cases h with
  | here => exact (l e.symm).elim
  | @more _ b _ m r =>
    exact ⟨encode b,⟨w,by simp,by rw [word_encode,e]; exact m⟩,(under_iff _ _).mpr r⟩

theorem step_cover (q x : ℕ) (p : under q x) :
    (∃ y, edge x y ∧ under q y) ∨
    ∀ j, lt j q → (∃ y, edge x y ∧ under j y) ∨ j < q ∧ under j x := by
  by_cases w : state q = word x
  · right
    rintro j (l|⟨e,t⟩)
    · have d := earlier_reachable localLaw (state_mem q) (state_mem j) l
      rw [w] at d
      refine .inl (proper ⟨p.1,d⟩ ?_)
      intro e
      rw [e,←w] at l
      exact Less.irrefl _ l
    exact .inr ⟨t,p.1,by rw [e]; exact p.2⟩
  exact .inl (proper p w)

#print axioms std_edge
#print axioms step_cover
end BLBMS.Number
