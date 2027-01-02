import Bound.Merge
import Bound.Lower
/-! Restriction of stored data and of qualifications before a terminal event. -/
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


theorem readBefore {A : World} {p q i e : A.N} (u : subread A p q)
    (l : live A q i) (k : live A p e) (v : precedes A p e i) :
    live A q e ∧ precedes A q e i := by
  obtain ⟨x,h⟩ := finalEvent A (readOk A u).2
  have m : precedes A p e x := by
    rcases lastCases A (readOk A u).2 h l with rfl|r
    · exact v
    exact earlierTrans A v ((readOrder A u l (last_live A _ _ (readOk A u).2 h)).mpr r)
  have t := readEarlier A u h k m
  exact ⟨t,(readOrder A u t l).mp v⟩

theorem readPrior {A : World} {p q e : A.N} (u : subread A p q)
    (l : live A q e) (n : ¬last A q e) : ¬last A p e ∧ trim A q e=trim A p e := by
  obtain ⟨j,h⟩ := finalEvent A (readOk A u).2
  have k := last_live A _ _ (readOk A u).2 h
  have m := (readOrder A u l k).mpr (toLast (readOk A u).2 l n h)
  exact ⟨beforeLast (readOk A u).1 (readLive A u l) (readLive A u k) m,
    readTrim A u h (readLive A u l) m⟩

theorem EarlierGrades.restrict (r : EarlierGrades t₀ Δ P₁ O) (u : subread 𝔸 P₁ P₂) :
    EarlierGrades t₀ Δ P₂ O := by
  intro i l n
  obtain ⟨m,v⟩ := readPrior u l n
  rw [v]
  exact r _ (readLive 𝔸 u l) m

theorem EarlierGrades.congr (r : EarlierGrades t₀ Δ P₁ O) (s : ok 𝔸 P₁)
    (u : PriorValues t₀ P₁ O O') : EarlierGrades t₀ Δ P₁ O' := by
  intro i l n
  rw [←u _ l n]
  exact (r _ l n).congr fun e h => u _ (pastTrim s l n h).1 (pastTrim s l n h).2

theorem Valid.congr (v : Valid t₀ G Δ P₁ O) (k : Agrees t₀ P₁ O O') :
    Valid t₀ G Δ P₁ O' :=
  ⟨v.1.congr k,v.2.1,v.2.2.congr v.1.1.1 k.prior⟩

theorem Valid.hide (v : Valid t₀ G Δ P₁ O) (u : hidden 𝔸 P₁ P₂ i₁) :
    Valid t₀ G Δ P₂ O := by
  obtain ⟨l,_,e⟩ := hideRead 𝔸 u
  exact ⟨v.1.restrict l,by rw [e]; exact v.2.1,v.2.2.restrict l⟩

theorem Storable.restrict (v : Storable t₀ P₁ b O) (u : subread 𝔸 P₁ P₂)
    (r : Ranked t₀ P₂ O) (e : EndsAt t₀ P₂ O c) (d : Numerical W)
    (l : W.has b) (k : W.has c) : Storable t₀ P₂ c O := by
  obtain ⟨h,w,j⟩ := v
  have a := j.restrict u
  exact ((r.congr a).save (fun i t =>
    (a _ (last_live 𝔸 _ _ r.1 t)).symm.trans (e _ t)) d k
    (label_local d l (Scope.lower l w) P₁)).congr a.symm

omit [OrderedBasis D] in
theorem Kept.support (f : fit 𝔸 d₁ P₁ H₁ P₂) (l : Kept t₀ d₁ P₁ O O₁)
    (r : Kept t₀ d₁ P₁ O O₂) (m : Agrees t₀ H₁ O₁ O₂) :
    AgreeOn t₀ d₁ P₂ D.B.zero O₁ O₂ := by
  intro i t
  rcases supportCases f t with h|⟨e,w,k,rfl⟩
  · exact m _ h
  exact (l _ k (fitTail 𝔸 f w)).symm.trans (r _ k (fitTail 𝔸 f w))

#print axioms Storable.restrict
#print axioms Valid.hide
#print axioms Kept.support
end GapStudy.ThreeSort.Local.Obj.BLBMS
