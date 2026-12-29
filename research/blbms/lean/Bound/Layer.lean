import Bound.Lower
import Bound.EventLaws
/-! Partial legality during completion. The selected vertices include all columns and are closed under the references actually used. -/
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


abbrev Active (A : World) (d p n e : A.N) :=
  live A p e ∧ chosen A d p n (vertex A e)

abbrev FixedSlot (A : World) (d p n i : A.N) :=
  live A p (slotE A i) ∧ chosen A d p n i

theorem FixedSlot.active {A : World} {d p n i : A.N} (v : FixedSlot A d p n i) :
    Active A d p n (slotE A i) := ⟨v.1,by rw [slotVertex A]; exact v.2⟩

theorem Active.slot {A : World} {d p n i : A.N} (v : Active A d p n (slotE A i)) :
    FixedSlot A d p n i := ⟨v.1,by rw [←slotVertex A (i:=i)]; exact v.2⟩

def Increasing (t : History.TrueArithmetic M) (d p n : M.N) (O : M.N → Obj D) :=
  ok (world D t) p ∧
  (∀ i, live (world D t) p (startE (world D t) i) → chosen (world D t) d p n i) ∧
  (∀ e, last (world D t) p e → Active (world D t) d p n e) ∧
  (∀ e, Active (world D t) d p n e → Admits (O e)) ∧
  ∀ e, Active (world D t) d p n e → ∀ u, Active (world D t) d p n u →
    precedes (world D t) p e u → mem (O e) (O u)

def Corners (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N)
    (O : M.N → Obj D) :=
  ∀ i, FixedSlot (world D t) d p n i → ∀ e, Active (world D t) d p n e →
    precedes (world D t) p e (slotE (world D t) i) →
    InHull Δ (baseLabel t O (siteOf (world D t) p i)) (atLabel t O i) (O e)

def Partners (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N)
    (O : M.N → Obj D) (i r j : M.N) :=
  ∀ k, chosen (world D t) d p n k → headsAt (world D t) p (ownerOf (world D t) p i) k →
    M.pred lessIndex k i → ∀ u, stars (world D t) p k r u →
      chosen (world D t) d p n u ∧ Sends Δ (baseLabel t O r) (atLabel t O j)
        (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i)
        (atLabel t O u) (atLabel t O k)

def Routed (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N)
    (O : M.N → Obj D) (i r j : M.N) :=
  chosen (world D t) d p n j ∧
  Arc Δ (baseLabel t O r) (atLabel t O j)
    (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i) ∧
  Partners t Δ d p n O i r j

def Tied (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N)
    (O : M.N → Obj D) (i : M.N) :=
  Routed t Δ d p n O i (parentOf (world D t) p i) (destOf (world D t) p i) ∧
  (markedAt (world D t) p i →
    Strong Δ (baseLabel t O (parentOf (world D t) p i))
      (atLabel t O (destOf (world D t) p i))
      (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i)) ∧
  (inside (world D t) p i →
    EntryPoint Δ (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i))

def Layer (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N)
    (O : M.N → Obj D) :=
  Increasing t d p n O ∧ Corners t Δ d p n O ∧
  ∀ i, FixedSlot (world D t) d p n i → isHead (world D t) p i → Tied t Δ d p n O i

def Reachable (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N)
    (O : M.N → Obj D) (i : M.N) :=
  FixedSlot (world D t) d p n i → isHead (world D t) p i →
  ∀ r j, ray (world D t) p i r j → M.pred lessIndex r (ownerOf (world D t) p i) →
    Routed t Δ d p n O i r j ∧
    (stars (world D t) p i r j →
      Strong Δ (baseLabel t O r) (atLabel t O j)
        (baseLabel t O (ownerOf (world D t) p i)) (atLabel t O i))

theorem complete_iff :
    Layer t₀ Δ d₁ P₁ (size 𝔸 P₁) O ↔ Legal t₀ Δ P₁ O := by
  have M : ok 𝔸 P₁ → ∀ e, live 𝔸 P₁ e → Active 𝔸 d₁ P₁ (size 𝔸 P₁) e :=
    fun h _ e => ⟨e,atSize 𝔸 h e⟩
  constructor
  · rintro ⟨r,t,v⟩
    have h := M r.1
    refine ⟨⟨r.1,fun _ l => r.2.2.2.1 _ (h _ l),
      fun _ l _ k => r.2.2.2.2 _ (h _ l) _ (h _ k)⟩,fun _ l _ k => t _ (h _ l).slot _ (h _ k),?_⟩
    intro i l g
    have a := v _ (h _ l).slot g
    refine ⟨⟨a.1.2.1,?_⟩,a.2⟩
    intro j u b y e
    exact (a.1.2.2 _ (h _ (friendLive 𝔸 r.1 l g u)).slot.2 u b _ e).2
  rintro ⟨r,t,v⟩
  have h := M r.1
  refine ⟨⟨r.1,?_,fun _ l => h _ (last_live 𝔸 _ _ r.1 l),
    fun _ m => r.admissibleAt m.1,fun _ m _ l => r.ascend m.1 l.1⟩,
    fun _ m _ l => t _ m.1 _ l.1,?_⟩
  · intro i m
    simpa only [startVertex] using (h _ m).2
  intro i l g
  have a := v _ l.1 g
  refine ⟨⟨(h _ (goalLive 𝔸 r.1 l.1 g)).slot.2,a.1.1,?_⟩,a.2⟩
  intro j _ u b y e
  exact ⟨(h _ (starsLive 𝔸 r.1 (friendLive 𝔸 r.1 l.1 g u) e)).slot.2,a.1.2 _ u b _ e⟩

#print axioms complete_iff
end GapStudy.ThreeSort.Local.Obj.BLBMS
