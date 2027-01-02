import Bound.BlankTest
import Bound.BareLaw
/-! Invariant of the auxiliary column at a fixed previous height. -/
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

variable {f₁ f₂ i₃ i₄ j₃ j₄ k₁ k₂ k₃ m₁ m₂ : M.N}


def AuxTable (t : History.TrueArithmetic M) (p x : M.N) (O : M.N → Obj D)
    (s : M.N) (U : M.N → Obj D) :=
  baseLabel t U (tip (world D t) s) = baseLabel t O (ownerOf (world D t) p x) ∧
  (∀ e, live (world D t) (priorTo (world D t) p x) e →
    precedes (world D t) (priorTo (world D t) p x) e (startE (world D t) (parentOf (world D t) p x)) →
    live (world D t) s e ∧ O e=U e) ∧
  ∀ k i, OlderStar (world D t) p x k i → ∃ j, headsAt (world D t) s (tip (world D t) s) j ∧
    stars (world D t) s j (parentOf (world D t) p x) i ∧ atLabel t O k=atLabel t U j

def AuxGrade (t : History.TrueArithmetic M) (Δ : Oracle D) (p x : M.N) (O : M.N → Obj D)
    (c : Obj D) (s : M.N) :=
  ∃ h, before h c ∧ Registered Δ 3 s c h ∧ AuxTable t p x O s (label t s c h)

theorem auxGrade_test (d : Numerical W) (s : Platform W τ δ) (p : NRead W τ ξ)
    (m : NRead W τ ζ) (a : Refers W τ u) (k : Refers W τ v) (b : Refers W τ w)
    (l : NRead W τ η) : Testable W τ (fun x =>
      AuxGrade t₀ (δ x) (ξ x) (ζ x) (label t₀ (ξ x) (u x) (v x)) (w x) (η x)) := by
  simp only [AuxGrade,AuxTable,OlderStar,baseLabel,atLabel]
  repeat' first | apply registered_test d | val_step

theorem auxGrade_plain (d : Numerical W) (s : W.has g) (v : W.has a)
    (w : W.has h) (l : W.has c) (p x i : M.N) :
    Plain W (OneArg D) (fun j =>
      AuxGrade t₀ (Ask g) p x (label t₀ p a h) c (stage 𝔸 i (getNat j))) :=
  plain5 (F:=fun g a h c j =>
    AuxGrade t₀ (Ask g) p x (label t₀ p a h) c (stage 𝔸 i (getNat j)))
    (fun l a k m j => auxGrade_test d (.full l) (.const d p) (.const d x)
      a k m (stage_read d i (.number d j)))
    (.const s) (.const v) (.const w) (.const l) (Mark.id W)

theorem auxGrade_mk (s : ok 𝔸 P₂) (r : Grade t₀ Δ 3 P₂ a O')
    (u : AuxTable t₀ P₁ i₁ O P₂ O') :
    AuxGrade t₀ Δ P₁ i₁ O a P₂ := by
  obtain ⟨h,l,k,w⟩ := r
  obtain ⟨e,f,v⟩ := u
  refine ⟨h,l,k,(w _ (tipLive s)).symm.trans e,?_,?_⟩
  · intro i g n
    obtain ⟨c,t⟩ := f i g n
    exact ⟨c,t.trans (w _ c)⟩
  intro i j m
  obtain ⟨n,g,b,y⟩ := v i j m
  exact ⟨_,g,b,y.trans (w _ (onTipHead 𝔸 s g))⟩

omit [OrderedBasis D] in
theorem startAux (s : ok 𝔸 P₁) (w : bare 𝔸 P₁ i₁) (O : M.N → Obj D) :
    AuxTable t₀ P₁ i₁ O (priorTo 𝔸 P₁ i₁) O := by
  obtain ⟨_,e,_,j⟩ := bareBefore 𝔸 s w
  refine ⟨by rw [e],fun _ l _ => ⟨l,rfl⟩,?_⟩
  intro x y m
  exact ⟨x,(j x y m).1,(j x y m).2,rfl⟩

#print axioms auxGrade_mk
#print axioms auxGrade_plain
end GapStudy.ThreeSort.Local.Obj.BLBMS
