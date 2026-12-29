import Bound.CopyTable
/-! Lower the current copy and use the identity shift at the entry. -/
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


theorem copies_test (d : Numerical W) (s : Platform W τ δ) (p : NRead W τ ξ)
    (a : Refers W τ u) (k : Refers W τ v) (l : NRead W τ η) :
    Testable W τ (fun x => Copies t₀ (δ x) (ξ x) (label t₀ (ξ x) (u x) (v x)) (u x) (η x)) := by
  simp only [Copies,CopyTable,HeadEnd,baseLabel]
  repeat' first | apply registered_test d | val_step

theorem copies_plain (d : Numerical W) (s : W.has g) (v : W.has a)
    (w : W.has h) (p i : M.N) :
    Plain W (OneArg D) (fun x =>
      Copies t₀ (Ask g) p (label t₀ p a h) a (stage 𝔸 i (getNat x))) :=
  plain4 (F:=fun g a h x =>
    Copies t₀ (Ask g) p (label t₀ p a h) a (stage 𝔸 i (getNat x)))
    (fun l a k j => copies_test d (.full l) (.const d p) a k (stage_read d i (.number d j)))
    (.const s) (.const v) (.const w) (Mark.id W)

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem copyStep (m : UpTo a z) (k : Admits a) (r : HeadEnd 𝔸 P₁ i₁)
    (w : Grade t₀ (Ask g) 3 P₁ a O)
    (t : EntryPoint (Ask g) (baseLabel t₀ O (tip 𝔸 P₁)) a)
    (f : RepeatCut 𝔸 P₁ i₁ H₁ P₂) (v : Copies t₀ (Ask g) P₁ O a H₁) :
    Copies t₀ (Ask g) P₁ O a P₂ := by
  obtain ⟨d,f,u,rfl,n⟩ := f
  obtain ⟨h,_,g',⟨j,y⟩,e,b⟩ := v
  have l := R₀.checked m k w
  obtain ⟨s,_,q⟩ := fitOk 𝔸 f
  have X := fitCut 𝔸 f
  have P := l.1.spot R₀ (w.ends s) m X.1
  rw [X.2] at P
  obtain ⟨c,z'⟩ := t.witness
  rw [e] at z'
  obtain ⟨V,W',A'⟩ := R₀.lower m k y (g'.grade t₀) z'
  have B : mem c (cutLabel t₀ d O) := by
    unfold cutLabel atLabel
    rw [w.end_eq s r.1]
    exact z'.2.2.1
  have N : MapsAhead t₀ (Ask g) d P₁ O V (cutBase t₀ d O) (cutLabel t₀ d O)
      (cutBase t₀ d O) (cutLabel t₀ d O) := by
    rintro i ⟨g'',t'⟩
    obtain ⟨l',k',e'⟩ := b i g'' (beforeLast s g'' X.1 t')
    rw [n _ g'' t',← A' _ l' k',←e']
    have v' := l.2.1 _ X.1 _ g'' t'
    rw [X.2] at v'
    obtain ⟨j,t₁,u'⟩ := v'
    exact ⟨j,t₁,u',u'⟩
  obtain ⟨U,w',k'⟩ := R₀.preCut m k w f u P.same z'.1 B W' N
  exact copies_mk q w' (copyTable_of_kept f r n k')

end Room

#print axioms Room.copyStep
end GapStudy.ThreeSort.Local.Obj.BLBMS
