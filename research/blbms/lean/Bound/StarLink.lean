import Bound.FrontMap
import Bound.DonorLaws
/-! Recover the stronger arc at a terminal star, following its entire donor chain. -/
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

theorem starLink (m : UpTo b z) (k : before h b)
    (l : Legal t₀ (Ask g) P₁ (label t₀ P₁ b h)) (w : starEnd 𝔸 P₁ i₁)
    (y : stars 𝔸 P₁ i₁ r₁ j₁) (t : M.pred lessIndex r₁ (ownerOf 𝔸 P₁ i₁)) :
    let O := label t₀ P₁ b h
    let p := baseLabel t₀ O r₁
    let a := atLabel t₀ O j₁
    let q := baseLabel t₀ O (ownerOf 𝔸 P₁ i₁)
    Shift (engine W t₀) g p a q b p ∧ Strong (Ask g) p a q b ∧
      CarriesHeads t₀ (Ask g) P₁ O i₁ r₁ j₁ := by
  let O := label t₀ P₁ b h
  have d := R₀.reach m
  have s := l.1.1
  obtain ⟨v,u,_⟩ := starData 𝔸 w
  have j := last_live 𝔸 _ _ s v
  have r := starsLive 𝔸 s j y
  have e := label_end t₀ P₁ b h
  have P := l.1.spot R₀ e m r
  have Q := l.1.spot R₀ e m j
  have R := liveSite 𝔸 r
  have T := liveSite 𝔸 j
  rw [starStart 𝔸 y] at P R
  rw [headSite 𝔸 u] at Q T
  have L := (complete_iff (d₁:=D.B.zero)).mpr l
  have B := Obj.earlier (L.1.compareRoots R T t)
  obtain ⟨⟨_,a,p⟩,x⟩ := L.reach R₀.numbers R₀.table d (Scope.lower d k) i₁
    ⟨j,by simpa only [slotVertex] using atSize 𝔸 s j⟩ u r₁ j₁ (asRay 𝔸 y) t
  have J := shift_of_arc P Q B a
  have S := x y
  have U : atLabel t₀ O i₁=b := label_last v
  change atLabel t₀ (label t₀ P₁ b h) i₁=b at U
  rw [U] at J S
  refine ⟨J,S,?_⟩
  intro x u' w' i t'
  exact (p x (by simpa only [slotVertex] using atSize 𝔸 s (friendLive 𝔸 s j u u'))
    u' w' i t').2

theorem donorBlock (m : UpTo b z) (e : EndsAt t₀ P₁ O b)
    (l : Legal t₀ (Ask g) P₁ O) (h : EarlierGrades t₀ (Ask g) P₁ O)
    (w : starEnd 𝔸 P₁ i₁) (y : stars 𝔸 P₁ i₁ r₁ j₁)
    (v : live 𝔸 (priorTo 𝔸 P₁ i₁) (slotE 𝔸 j₁))
    (q : block 𝔸 (priorTo 𝔸 P₁ i₁) j₁=block 𝔸 P₁ j₁) :
    Grade t₀ (Ask g) 3 (block 𝔸 P₁ j₁) (atLabel t₀ O j₁) O := by
  obtain ⟨r,s,_⟩ := starData 𝔸 w
  have d := priorHead 𝔸 l.1.1 r s
  obtain ⟨_,_,u,a,t⟩ := R₀.predecessor m l e h d
  rw [←q]
  exact R₀.whole u a t v (readBackHead 𝔸 (previousRead 𝔸 d).1 v
    (starHead 𝔸 l.1.1 s y).1)

end Room

#print axioms Room.starLink
#print axioms Room.donorBlock
end GapStudy.ThreeSort.Local.Obj.BLBMS
