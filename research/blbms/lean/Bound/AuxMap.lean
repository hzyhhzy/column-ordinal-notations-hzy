import Bound.AuxTable
/-! The last unmarked head carries all queried partners through the auxiliary column. -/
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


namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem simpleLink (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (l : Legal t₀ (Ask g) P₁ O) (w : bare 𝔸 P₁ i₁) (v : PivotRule 𝔸 P₁ i₁ d₁) :
    Shift (engine W t₀) g (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O)
      (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) b (cutBase t₀ d₁ O) ∧
    CarriesHeads t₀ (Ask g) P₁ O i₁ (source 𝔸 d₁) (pivot 𝔸 d₁) := by
  obtain ⟨u,h,_⟩ := bareData 𝔸 w
  have r := last_live 𝔸 _ _ l.1.1 u
  have Q := l.1.spot R₀ e m r
  have P := l.1.spot R₀ e m (goalLive 𝔸 l.1.1 r h)
  rw [headSite 𝔸 h] at Q
  rw [goalSite 𝔸 l.1.1 h] at P
  obtain ⟨a,k⟩ := (l.2.2 _ r h).1
  have J := shift_of_arc P Q (Obj.earlier (l.1.bases r h)) a
  have E : atLabel t₀ O i₁=b := e _ u
  rw [E] at J
  rw [cutBase,cutLabel,v.2.1,v.2.2.1]
  exact ⟨J,k⟩
end Room

theorem auxMap (f : fit 𝔸 d₁ H₂ H₁ P₂)
    (r : subread 𝔸 (priorTo 𝔸 P₁ i₁) H₂) (l : Ranked t₀ H₂ O)
    (v : PivotRule 𝔸 P₁ i₁ d₁) (w : bare 𝔸 P₁ i₁) (e : EndsAt t₀ P₁ O b)
    (u : AuxTable t₀ P₁ i₁ O H₁ O')
    (J : Shift (engine W t₀) g (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O)
      (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) b (cutBase t₀ d₁ O))
    (C : CarriesHeads t₀ (Ask g) P₁ O i₁ (source 𝔸 d₁) (pivot 𝔸 d₁)) :
    MapsAhead t₀ (Ask g) d₁ H₂ O O' (cutBase t₀ d₁ O) (cutLabel t₀ d₁ O)
      (baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)) b := by
  refine frontMap f l J ?_ u.1 ?_
  · intro i m k
    have t := (readOrder 𝔸 r m (sourceLive f)).mpr k
    rw [v.2.1] at t
    exact (u.2.1 i (readLive 𝔸 r m) t).2
  intro i h d
  obtain ⟨j,t⟩ := frontPair 𝔸 f h d
  rw [v.2.1] at h t
  obtain ⟨k,B⟩ := v.2.2.2 i (readHeads 𝔸 r h) d
  obtain ⟨a,U,V,Z⟩ := u.2.2 k i B
  have F := uniquePartner 𝔸 (fitOk 𝔸 f).2.1 j U t V
  rw [F,←Z]
  have E : atLabel t₀ O i₁=b := e _ (bareData 𝔸 w).1
  rw [←E]
  exact C k B.1 B.2.1 i (by rw [v.2.1]; exact B.2.2)

#print axioms Room.simpleLink
#print axioms auxMap
end GapStudy.ThreeSort.Local.Obj.BLBMS
