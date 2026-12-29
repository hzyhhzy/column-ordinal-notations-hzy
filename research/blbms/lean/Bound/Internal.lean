import Bound.Step
/-! Internal induction. All uses require a proof that the
induction predicate has bounded separation in the working scope. -/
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
variable {F : Obj D → Obj D → Obj D → Prop}
variable {E : Engine W} {V : Obj D → Obj D → Prop}

variable {P H I : Obj D → Prop} {T₀ : Obj D → Obj D → Prop}
variable {C : Play W}
variable {Y : Type} {υ : Input D Y} {π : Y → X} {σ : Y → Obj D}
    {ξ η ζ : X → M.N} {P₀ : X → M.N → Prop}
variable {t₀ : History.TrueArithmetic M}
open OneY.PairPTO.ACA (lessIndex)
open Arith (World genuine)

open _root_.BLBMS.Numeric
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {P₁ P₂ H₁ H₂ e₁ e₂ e₃ r₁ r₂ i₁ i₂ j₁ j₂ n₁ n₂ d₁ d₂ : M.N}
    {ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : X → M.N}
variable {O O' O₁ O₂ O₃ : M.N → Obj D}

local notation "𝔸" => world D t₀

variable {B₁ B₂ Z₀ : Obj D → Obj D → Prop} {A₁ A₂ : M.N → Obj D → Prop}
    {B₀ : M.N → Prop}


theorem internal_strong (d : Numerical W)
    (t : Plain W (OneArg D) (fun x => B₀ (getNat x)))
    (step : ∀ n, (∀ i, M.pred lessIndex i n → B₀ i) → B₀ n) :
    ∀ n, B₀ n := by
  have f : ∀ x : Obj D, Here x → B₀ (getNat x) := by
    apply (well_mem d.omega).induct d.omega (t.fast.sep d.omega)
    intro x u s
    obtain ⟨n,rfl⟩ := (numbers _).mp u
    rw [getNat_nat]
    apply step
    intro i k
    simpa only [getNat_nat] using s _ (nat_mem D i) ((nat_lt _ i n).mpr k)
  intro n
  simpa only [getNat_nat] using f _ (nat_mem D n)

theorem internal_induct (d : Numerical W)
    (t : Plain W (OneArg D) (fun x => B₀ (getNat x)))
    (start : B₀ D.B.zero) (step : ∀ n, B₀ n → B₀ (D.B.succ n)) :
    ∀ n, B₀ n := by
  apply internal_strong (B₀:=B₀) d t
  intro n ih
  rcases D.B.ar.pred n with rfl|⟨m,rfl⟩
  · exact start
  exact step _ (ih m (D.B.ar.lt_succ m))

theorem below_succ (D : Basis M) [OrderedBasis D] (i j : M.N) :
    M.pred lessIndex i (D.B.succ j) ↔ M.pred lessIndex i j ∨ i=j := by
  rw [←nat_lt D,nat_succ,nat_lt,(nat_inj D).eq_iff]

theorem strong_level (o : Admits b) (w : W.has b)
    (p : Plain W (OneArg D) P)
    (step : ∀ x, UpTo x b → (∀ y, mem y x → P y) → P x) :
    ∀ x, UpTo x b → P x := by
  have d : ∀ x, mem x b → P x := by
    refine (well_mem w).induct w (p.fast.sep w) ?_
    intro x h r
    exact step x (.inl h) fun y k => r y (o.ord.1 _ h _ k) k
  rintro x (k|rfl)
  · exact d x k
  exact step _ (.inr rfl) d

theorem local_of_two (p : Plain W (TwoArgs D) (fun x => U x.1 x.2)) :
    LocalRelation W U :=
  fun _ _ _ _ l r => p.comp (Subst.two l r)

def LocalTable (W : Scope D) (S : M.N → Obj D → Prop) :=
  LocalRelation W (fun i x => S (getNat i) x)

def Seen (a : Obj D) (S : M.N → Obj D → Prop) (n h : Obj D) :=
  ∀ i, Here i → ∀ y, before y a →
    (At h i y ↔ mem i n ∧ S (getNat i) y)

theorem seen_plain (d : Numerical W) (l : LocalTable W A₁) (r : W.has a)
    (j : Mark W τ u) (k : Mark W τ v) :
    Plain W τ (fun x => Seen a A₁ (u x) (v x)) := by
  refine Plain.each (R:=fun x i => ∀ y, before y a →
    (At (v x) i y ↔ mem i (u x) ∧ A₁ (getNat i) y)) false (Mark.const d.omega) ?_
  refine Plain.each (τ:=extra τ) (R:=fun x y => At (v x.1) x.2 y ↔
    mem x.2 (u x.1) ∧ A₁ (getNat x.2) y) true (Mark.const r) ?_
  have i := (Mark.snd W τ).fst
  have y := Mark.snd W (extra τ)
  exact (entry_plain k.fst.fst i y).iff ((Plain.mem i j.fst.fst).and (l i y))

#print axioms internal_induct
end GapStudy.ThreeSort.Local.Obj.BLBMS
