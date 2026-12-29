import Bound.LiftCode
/-! Basic arithmetic vocabulary and the first two transfer laws. -/
namespace BLBMS.Numeric
open GapStudy.ThreeSort.Local.Arith
open OneY.PairPTO.ACA (lessIndex)
open BLBMS.Logic Encodable
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def okFn (z : ℕ) : Prop :=
  encode (total Frame z) = z ∧ (total Frame z).Ok

theorem okCode : Present okFn := by
  unfold okFn
  express

abbrev ok (A : World) (p : A.N) :=
  readP okCode A p

@[std_graph] theorem ok_std (p : ℕ) :
    ok genuine p ↔
      encode (total Frame p) = p ∧ (total Frame p).Ok :=
  evalP okCode (p)

def liveFn (z : ℕ × ℕ) : Prop :=
  encode (total Event z.2) = z.2 ∧ (total Frame z.1).Live (total Event z.2)

theorem liveCode : Present liveFn := by
  unfold liveFn
  express

abbrev live (A : World) (p e : A.N) :=
  readP liveCode A (A.raw.pair p e)

@[std_graph] theorem live_std (p e : ℕ) :
    live genuine p e ↔
      encode (total Event e) = e ∧ (total Frame p).Live (total Event e) :=
  evalP liveCode (p,e)

def lastFn (z : ℕ × ℕ) : Prop :=
  encode (total Event z.2) = z.2 ∧ (total Frame z.1).Last (total Event z.2)

theorem lastCode : Present lastFn := by
  unfold lastFn
  express

abbrev last (A : World) (p e : A.N) :=
  readP lastCode A (A.raw.pair p e)

@[std_graph] theorem last_std (p e : ℕ) :
    last genuine p e ↔
      encode (total Event e) = e ∧ (total Frame p).Last (total Event e) :=
  evalP lastCode (p,e)

def precedesFn (z : ℕ × ℕ × ℕ) : Prop :=
  Event.lt (total Frame z.1).a (total Event z.2.1) (total Event z.2.2)

theorem precedesCode : Present precedesFn := by
  unfold precedesFn
  express

abbrev precedes (A : World) (p e u : A.N) :=
  readP precedesCode A (A.raw.pair p (A.raw.pair e u))

@[std_graph] theorem precedes_std (p e u : ℕ) :
    precedes genuine p e u ↔
      Event.lt (total Frame p).a (total Event e) (total Event u) :=
  evalP precedesCode (p,e,u)

def trimFn (z : ℕ × ℕ) : Frame :=
  (total Frame z.1).trim (total Event z.2)

theorem trimCode : Primrec trimFn := by
  unfold trimFn
  express

abbrev trim (A : World) (p e : A.N) :=
  readF trimCode A (A.raw.pair p e)

@[std_graph] theorem trim_std (p e : ℕ) :
    trim genuine p e =
      encode ((total Frame p).trim (total Event e)) :=
  evalF trimCode (p,e)

def startEFn (z : ℕ) : Event :=
  Event.start z

theorem startECode : Primrec startEFn := by
  unfold startEFn
  express

abbrev startE (A : World) (x : A.N) :=
  readF startECode A x

@[std_graph] theorem startE_std (x : ℕ) :
    startE genuine x =
      encode (Event.start x) :=
  evalF startECode (x)

def tipFn (z : ℕ) : ℕ :=
  (total Frame z).tip

theorem tipCode : Primrec tipFn := by
  unfold tipFn
  express

abbrev tip (A : World) (p : A.N) :=
  readF tipCode A p

@[std_graph] theorem tip_std (p : ℕ) :
    tip genuine p =
      (total Frame p).tip :=
  evalF tipCode (p)


theorem last_live (A : World) :
    ∀ p e, ok A p → last A p e → live A p e := by
  model_fact A
  simp only [std_graph]
  exact fun _ _ hp he => ⟨he.1,he.2.live hp.2⟩

theorem trim_ok (A : World) :
    ∀ p e, ok A p → live A p e → ok A (trim A p e) := by
  model_fact A
  simp only [std_graph,total_encode]
  exact fun _ _ hp he => ⟨trivial,he.2.project hp.2⟩

#print axioms trim_ok

end
end BLBMS.Numeric
