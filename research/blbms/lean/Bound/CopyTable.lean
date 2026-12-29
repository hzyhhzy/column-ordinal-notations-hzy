import Bound.SeriesInduct
import Bound.BlankLaw
/-! A copy keeps all events strictly before the hidden entry. -/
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


theorem Point.same (P : Point E g p a) : Shift E g p a p a p := by
  refine ⟨P,P,P.base,.inr rfl,.inr rfl,fun _ _ => Iff.rfl,?_⟩
  rintro x _ y _ ⟨_,_,h,k⟩
  obtain rfl := P.det h k
  refine ⟨Iff.rfl,?_⟩
  rintro u _ v _ ⟨_,_,r,s⟩
  obtain rfl := P.det r s
  exact ⟨Iff.rfl,Iff.rfl⟩

def CopyTable (t : History.TrueArithmetic M) (p : M.N) (O : M.N → Obj D)
    (s : M.N) (U : M.N → Obj D) :=
  (∃ j, HeadEnd (world D t) s j) ∧
  baseLabel t O (tip (world D t) p) = baseLabel t U (tip (world D t) s) ∧
  ∀ e, live (world D t) p e → ¬last (world D t) p e →
    live (world D t) s e ∧ ¬last (world D t) s e ∧ O e=U e

def Copies (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N) (O : M.N → Obj D)
    (a : Obj D) (s : M.N) :=
  ∃ h, before h a ∧ Registered Δ 3 s a h ∧ CopyTable t p O s (label t s a h)

theorem HeadEnd.base {A : World} {p i : A.N} (s : ok A p) (v : HeadEnd A p i) :
    siteOf A p i = tip A p := (slotRow A).symm.trans (lastRow A s v.1)

theorem HeadEnd.tipLive {A : World} {p i : A.N} (s : ok A p) (v : HeadEnd A p i) :
    live A p (startE A (tip A p)) := by
  rw [←v.base s]
  exact liveSite A (last_live A _ _ s v.1)

omit [OrderedBasis D] in
theorem copyTable_of_kept (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (v : HeadEnd 𝔸 P₁ (pivot 𝔸 d₁))
    (m : ∀ e, live 𝔸 P₁ e → precedes 𝔸 P₁ e (slotE 𝔸 (pivot 𝔸 d₁)) → push 𝔸 d₁ e=e)
    (w : Kept t₀ d₁ P₁ O O') :
    CopyTable t₀ P₁ O P₂ O' := by
  obtain ⟨s,_,t⟩ := fitOk 𝔸 f
  obtain ⟨a,b⟩ := fitLast 𝔸 f v.1
  obtain ⟨h,j⟩ := tipHead 𝔸 f v.1 v.2.1
  refine ⟨⟨_,by rw [pushSlot 𝔸] at b; exact b,h,mt j.mpr v.2.2⟩,w.tip_eq f,?_⟩
  intro e l n
  have k := toLast s l n v.1
  have g := (partEarlier 𝔸 f l k).1
  have u := fitLive 𝔸 f g l
  have r := (fitOrder 𝔸 f g (fitTail 𝔸 f a) l (fitCut 𝔸 f).1).mpr k
  have z := beforeLast t u (last_live 𝔸 _ _ t b) r
  have y := w e l g
  rw [m e l k] at u z y
  exact ⟨u,z,y⟩

theorem copies_mk (s : ok 𝔸 P₂) (r : Grade t₀ Δ 3 P₂ a O') (u : CopyTable t₀ P₁ O P₂ O') :
    Copies t₀ Δ P₁ O a P₂ := by
  obtain ⟨h,l,k,w⟩ := r
  obtain ⟨⟨j,b⟩,e,f⟩ := u
  refine ⟨h,l,k,⟨_,b⟩,e.trans (w _ (b.tipLive s)),?_⟩
  intro i g n
  obtain ⟨c,d,t⟩ := f i g n
  exact ⟨c,d,t.trans (w _ c)⟩

#print axioms Point.same
#print axioms copyTable_of_kept
#print axioms copies_mk
end GapStudy.ThreeSort.Local.Obj.BLBMS
