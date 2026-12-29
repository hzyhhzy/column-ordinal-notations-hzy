import Bound.BareLow
import Bound.BareHigh
import Bound.ChangeLaws
/-! Changing a last value leaves every strict chronological projection intact. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v₀ w : X → Obj D} {R : X → Obj D → Prop}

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


def PriorValues (t : History.TrueArithmetic M) (p : M.N) (O O' : M.N → Obj D) :=
  ∀ e, live (world D t) p e → ¬last (world D t) p e → O e = O' e

def HeadEnd (A : World) (p i : A.N) :=
  last A p (slotE A i) ∧ isHead A p i ∧ ¬markedAt A p i

theorem beforeLast {A : World} {p i j : A.N} (s : ok A p)
    (_m : live A p i) (n : live A p j) (l : precedes A p i j) : ¬ last A p i := by
  intro k
  rcases lastCases A s k n with rfl|h
  · exact earlierNe A l rfl
  exact earlierNe A (earlierTrans A l h) rfl

theorem toLast {A : World} {p i j : A.N} (s : ok A p)
    (m : live A p i) (n : ¬last A p i) (l : last A p j) : precedes A p i j :=
  (lastCases A s l m).resolve_left (fun e => n (e.symm ▸ l))

theorem pastTrim {A : World} {p i j : A.N} (s : ok A p)
    (m : live A p i) (n : ¬last A p i) (k : live A (trim A p i) j) :
    live A p j ∧ ¬last A p j := by
  have u := trimRead A s m
  have a := readLive A u k
  refine ⟨a,?_⟩
  rcases lastCases A (readOk A u).2 (endTrim A s m) k with rfl|t
  · exact n
  exact beforeLast s a m ((readOrder A u k (last_live A _ _ (readOk A u).2
    (endTrim A s m))).mpr t)

theorem Ranked.prior (r : Ranked t₀ P₁ (label t₀ P₁ a h)) (b : Obj D) :
    PriorValues t₀ P₁ (label t₀ P₁ a h) (label t₀ P₁ b h) :=
  fun _ m n => (Stored.read ⟨n,r.stored m n⟩).symm

namespace PriorValues
variable (v : PriorValues t₀ P₁ O O')
include v

omit [OrderedBasis D] in
theorem symm : PriorValues t₀ P₁ O' O := fun _ l n => (v _ l n).symm
omit [OrderedBasis D] in
theorem trans (t : PriorValues t₀ P₁ O' O₁) : PriorValues t₀ P₁ O O₁ :=
  fun _ l n => (v _ l n).trans (t _ l n)

omit [OrderedBasis D] in
theorem agrees (_s : ok 𝔸 P₁) (l : EndsAt t₀ P₁ O b) (k : EndsAt t₀ P₁ O' b) :
    Agrees t₀ P₁ O O' := by
  intro i m
  by_cases u : last 𝔸 P₁ i
  · exact (l _ u).trans (k _ u).symm
  exact v _ m u

omit [OrderedBasis D] in
theorem trim_eq (s : ok 𝔸 P₁) (m : live 𝔸 P₁ e₁) (n : ¬last 𝔸 P₁ e₁) :
    Agrees t₀ (trim 𝔸 P₁ e₁) O O' :=
  fun _ k => v _ (pastTrim s m n k).1 (pastTrim s m n k).2

theorem grades (s : ok 𝔸 P₁) (k : EarlierGrades t₀ Δ P₁ O) :
    EarlierGrades t₀ Δ P₁ O' := by
  intro i m n
  rw [←v _ m n]
  exact (k i m n).congr (v.trim_eq s m n)

omit [OrderedBasis D] in
theorem base (s : ok 𝔸 P₁) (l : live 𝔸 P₁ (slotE 𝔸 i₁)) :
    baseLabel t₀ O (siteOf 𝔸 P₁ i₁)=baseLabel t₀ O' (siteOf 𝔸 P₁ i₁) :=
  v _ (liveSite 𝔸 l) (beforeLast s (liveSite 𝔸 l) l (slotBefore 𝔸 (p:=P₁) (x:=i₁)))

omit [OrderedBasis D] in
theorem head (s : ok 𝔸 P₁) (h : HeadEnd 𝔸 P₁ i₁) :
    baseLabel t₀ O (tip 𝔸 P₁) = baseLabel t₀ O' (tip 𝔸 P₁) := by
  have b := v.base s (last_live 𝔸 _ _ s h.1)
  rwa [←slotRow 𝔸,lastRow 𝔸 s h.1] at b
end PriorValues

#print axioms PriorValues.head
#print axioms PriorValues.grades
end GapStudy.ThreeSort.Local.Obj.BLBMS
