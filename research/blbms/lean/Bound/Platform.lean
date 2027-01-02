import Bound.Candidate
/-! Formulas that can be tested against either a registered table or
the restriction of that table to earlier cells. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

variable {δ : X → Oracle D} {m n : ℕ} {U : Obj D → Obj D → Prop}

inductive Platform (W : Scope D) (τ : Input D X) : (X → Oracle D) → Prop
  | full {g : X → Obj D} (p : Refers W τ g) : Platform W τ (fun x => Ask (g x))
  | part {g b i : X → Obj D} (p : Refers W τ g) (q : Refers W τ b) (s : Refers W τ i) :
      Platform W τ (fun x => Window (g x) (b x) (i x))

theorem Platform.fst (m : Platform W τ δ) : Platform W (extra τ) (fun x => δ x.1) := by
  cases m with
  | full p => exact .full p.fst
  | part p q r => exact .part p.fst q.fst r.fst

theorem Platform.unbind {s : X × Obj D → Oracle D}
    (e : ∀ x, s (x.1,omegaObj D) = s x)
    (p : Platform W τ (fun x => s (x,omegaObj D))) : Platform W (extra τ) s :=
  (show (fun x : X × Obj D => s (x.1,omegaObj D)) = s from funext e) ▸ p.fst

theorem Platform.test (d : Numerical W) (e : Platform W τ δ)
    (p : Refers W τ u) (q : Refers W τ v) (r : Refers W τ w) :
    Testable W τ (fun x => δ x (u x) (v x) (w x)) := by
  cases e with
  | full a => exact ask_test a p q r
  | part a b c => exact window_test d a b c p q r

theorem Platform.run (d : Numerical W) (e : Platform W τ δ)
    (p : Refers W τ u) (q : Refers W τ v) (r : Refers W τ w) (s : Refers W τ u₁) :
    Testable W τ (fun x => Run (δ x) (u x) (v x) (w x) (u₁ x)) := by
  unfold Run
  apply Testable.exPrior p
  exact ((triple_test (Refers.snd W τ) q.fst r.fst s.fst).and
    (e.fst.test d p.fst (tag_test d _) (Refers.snd W τ)))

/-- Codes for constructors. Decoding only inspects the two earlier
objects in an ordered pair. -/
noncomputable def Node (n : ℕ) (x : Obj D) : Obj D := pair (tag D n) x

theorem node_eq : Node m x = Node n y ↔ m=n ∧ x=y := by
  refine ⟨fun h => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  obtain ⟨t,u⟩ := pair_injective h
  exact ⟨Terms.tag_injective _ t,u⟩

theorem node_low (n : ℕ) (x : Obj D) : before x (Node n x) := (before_pair _ _).2

theorem node_below (h : Admits a) (n : ℕ) (u : before x a) : before (Node n x) a :=
  h.pack (h.lt (tag_mem _ _)) u

theorem node_test (d : Numerical W) (n : ℕ) (h : Refers W τ u) (l : Refers W τ v) :
    Testable W τ (fun z => u z = Node n (v z)) := h.pair (tag_test d n) l

def WithArg (F : Obj D → Obj D → Prop) (n : ℕ) (i v : Obj D) :=
  ∃ z, before z i ∧ i=Node n z ∧ F z v

theorem withArg_iff : WithArg U n (Node m x) y ↔ m=n ∧ U x y := by
  refine ⟨?_,?_⟩
  · rintro ⟨z,_,e,h⟩
    obtain ⟨rfl,rfl⟩ := node_eq.mp e
    exact ⟨rfl,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨_,node_low _ _,rfl,h⟩

macro "calc_step" : tactic => `(tactic|
  first
    | assumption
    | refine Platform.unbind (fun _ => rfl) ?_
    | apply Platform.run (by assumption)
    | apply triple_test
    | apply node_test (by assumption)
    | apply Refers.admits (by assumption)
    | apply Refers.here (by assumption)
    | apply tag_test (by assumption)
    | apply Refers.entry
    | apply Platform.test (by assumption)
    | bounded_step)

end GapStudy.ThreeSort.Local.Obj.BLBMS
