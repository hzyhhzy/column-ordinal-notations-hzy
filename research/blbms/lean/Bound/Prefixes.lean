import Bound.Project
import Bound.EarlierLaws
/-! Earlier grades give the exact predecessor, and a whole head retains its grade. -/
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


theorem EarlierGrades.previous (r : EarlierGrades t₀ Δ P₁ O)
    (h : previous 𝔸 P₁ P₂ e₁) (s : last 𝔸 P₂ e₂) :
    Grade t₀ Δ 3 P₂ (O e₂) O := by
  obtain ⟨j,l⟩ := previousRead 𝔸 h
  obtain ⟨p,q⟩ := readOk 𝔸 j
  obtain ⟨d,k⟩ := (previousLive 𝔸 h).mp (last_live 𝔸 _ _ q s)
  have v := r _ d (beforeLast p d (last_live 𝔸 _ _ p l) k)
  rwa [priorTrim 𝔸 h s] at v

theorem Ranked.uptoRead (r : Ranked t₀ P₁ O) (e : EndsAt t₀ P₁ O b)
    (s : subread 𝔸 P₁ P₂) (l : last 𝔸 P₂ e₁) : UpTo (O e₁) b :=
  r.upto e (readLive 𝔸 s (last_live 𝔸 _ _ (readOk 𝔸 s).2 l))

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem whole (m : UpTo b z) (a : Admits b) (w : Grade t₀ (Ask g) 3 P₁ b O)
    (v : live 𝔸 P₁ (slotE 𝔸 i₁)) (h : isHead 𝔸 P₁ i₁) :
    Grade t₀ (Ask g) 3 (block 𝔸 P₁ i₁) (atLabel t₀ O i₁) O := by
  rcases wholeBlock 𝔸 (R₀.ranked m a w).1 v h with j|j
  · exact R₀.hide m a w j
  rw [j]
  exact R₀.prefixGrade m a w v

theorem predecessor (m : UpTo b z) (w : Legal t₀ (Ask g) P₁ O) (e : EndsAt t₀ P₁ O b)
    (r : EarlierGrades t₀ (Ask g) P₁ O) (h : previous 𝔸 P₁ P₂ e₁) :
    ∃ c, mem c b ∧ UpTo c z ∧ Admits c ∧ Grade t₀ (Ask g) 3 P₂ c O := by
  obtain ⟨s,l⟩ := previousRead 𝔸 h
  obtain ⟨p,q⟩ := readOk 𝔸 s
  obtain ⟨u,g⟩ := finalEvent 𝔸 q
  obtain ⟨i,j⟩ := (previousLive 𝔸 h).mp (last_live 𝔸 _ _ q g)
  have v := w.1.below e i (beforeLast p i (last_live 𝔸 _ _ p l) j)
  exact ⟨_,v,.inl (m.lower R₀.ordinal v),w.1.admissibleAt i,r.previous h g⟩

theorem closeWord (m : UpTo b z) (w : Legal t₀ (Ask g) P₁ O) (e : EndsAt t₀ P₁ O b)
    (r : EarlierGrades t₀ (Ask g) P₁ O) (h : shut 𝔸 P₁) : Live D G (word 𝔸 P₁) := by
  obtain ⟨p,k,l⟩ := priorClose 𝔸 w.1.1 h
  obtain ⟨_,_,u,a,g⟩ := R₀.predecessor m w e r k
  rw [←l]
  exact R₀.member u a g

end Room

#print axioms Room.whole
#print axioms Room.predecessor
#print axioms Room.closeWord
end GapStudy.ThreeSort.Local.Obj.BLBMS
