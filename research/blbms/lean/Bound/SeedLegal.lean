import Bound.SimpleTest
import Bound.SeedLaws
/-! A sequence of candidate pairs satisfies all the constraints on a seed. -/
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


theorem sparse_read {A : World} {i j : A.N}
    (s : Sparse A i) (r : subread A i j) : Sparse A j := by
  constructor
  · intro x u e v w
    have l := s.1 x (readLive A r u) e (readLive A r v) ((readOrder A r v u).mpr w)
    rw [readSite A r u] at l
    exact l.imp_right (readOrder A r v (liveSite A u)).mp
  intro x h
  obtain ⟨e,_,_,g⟩ := readPointer A r h
  obtain ⟨a,f⟩ := s.2 x (readHead A r h)
  rw [e] at f
  exact ⟨mt g.mpr a,fun k m => f k (readHeads A r m)⟩

def Paired (t : History.TrueArithmetic M) (Δ : Oracle D) (κ z : Obj D) (p : M.N)
    (O : M.N → Obj D) :=
  ∀ i, live (world D t) p (slotE (world D t) i) →
    Candidate Δ κ z (baseLabel t O (siteOf (world D t) p i)) (atLabel t O i)

theorem Paired.congr (v : Paired t₀ Δ x z P₁ O) (e : Agrees t₀ P₁ O O') :
    Paired t₀ Δ x z P₁ O' := by
  intro i l
  unfold baseLabel atLabel
  rw [←e _ (liveSite 𝔸 l),←e _ l]
  exact v _ l

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem sparseLegal (m : UpTo a z) (s : Sparse 𝔸 P₁)
    (r : Ranked t₀ P₁ O) (e : EndsAt t₀ P₁ O a) (p : Paired t₀ (Ask g) x z P₁ O) :
    Legal t₀ (Ask g) P₁ O := by
  refine ⟨r,?_,?_⟩
  · intro i l j v d
    have P := r.spot R₀ e m l
    rcases s.1 i l j v d with rfl|t
    · exact P.hull_arg
    exact P.hull_lit (Obj.earlier (r.ascend v (liveSite 𝔸 l) t))
  intro i l h
  have k := goalLive 𝔸 r.1 l h
  have u := p _ l
  have v := p _ k
  have t := liveSite 𝔸 l
  rw [headSite 𝔸 h] at u t
  rw [goalSite 𝔸 r.1 h] at v
  have j := v.step (r.ascend k t (goalBefore 𝔸 r.1 l h)) u
  obtain ⟨g',f⟩ := s.2 i h
  refine ⟨⟨j,?_⟩,fun w => (g' w).elim,fun _ => u.2.2.2.2.1⟩
  intro k w a
  obtain rfl := f k w
  exact (indexSelf 𝔸 a).elim

end Room

#print axioms Room.sparseLegal
end GapStudy.ThreeSort.Local.Obj.BLBMS
