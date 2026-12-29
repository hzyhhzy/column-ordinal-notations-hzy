import Bound.Revalue
/-! Full qualification is preserved by an allowed substitution
and by chronological restriction. -/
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


def Storable (t : History.TrueArithmetic M) (p : M.N) (b : Obj D) (O : M.N → Obj D) :=
  ∃ h, before h b ∧ Agrees t p O (label t p b h)

theorem Grade.storable (r : Grade t₀ Δ n P₁ b O) : Storable t₀ P₁ b O := by
  obtain ⟨x,m,_,h⟩ := r
  exact ⟨x,m,h⟩

theorem Grade.ends (r : Grade t₀ Δ n P₁ b O) (s : ok 𝔸 P₁) : EndsAt t₀ P₁ O b :=
  fun _ t => r.end_eq s t

theorem Storable.ends (r : Storable t₀ P₁ b O) (s : ok 𝔸 P₁) : EndsAt t₀ P₁ O b := by
  obtain ⟨x,_,d⟩ := r
  exact fun _ t => (d _ (last_live 𝔸 _ _ s t)).trans (label_last t)

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem step (m : UpTo b z) (a : Admits b) (r : Grade t₀ (Ask g) 3 P₁ b O)
    (v : Substitute t₀ (Ask g) P₁ P₂ O O') (s : Storable t₀ P₂ b O') :
    Grade t₀ (Ask g) 3 P₂ b O' := by
  obtain ⟨h,_,f,d⟩ := r
  obtain ⟨k,l,e⟩ := s
  have w := R₀.current m a (.inr rfl) (enough_full _ _ _) f
  have j := (window_view g b 3).symm.fullStep w.1.1 (label_end _ _ _ _) (label_end _ _ _ _)
    (v.congr d e)
  obtain ⟨p,q⟩ := registered_iff.mp f
  have u := board_low a l P₂
  have I := ((R₀.ask m p (.inr rfl)).mp q).step a (trial_iff.mpr j) u
  exact ⟨k,l,registered_iff.mpr ⟨u,(R₀.ask m u (.inr rfl)).mpr I⟩,e⟩

theorem prefixGrade (m : UpTo b z) (a : Admits b) (r : Grade t₀ (Ask g) 3 P₁ b O)
    (w : live 𝔸 P₁ e₁) : Grade t₀ (Ask g) 3 (trim 𝔸 P₁ e₁) (O e₁) O := by
  have k := R₀.full m a r
  by_cases u : last 𝔸 P₁ e₁
  · rw [trimLast 𝔸 k.1.1.1 u,r.end_eq k.1.1.1 u]
    exact r
  exact k.2.2 _ w u

theorem ranked (m : UpTo b z) (a : Admits b) (r : Grade t₀ (Ask g) 3 P₁ b O) :
    Ranked t₀ P₁ O := (R₀.full m a r).1.1

theorem checked (m : UpTo b z) (a : Admits b) (r : Grade t₀ (Ask g) 3 P₁ b O) :
    Legal t₀ (Ask g) P₁ O := (R₀.full m a r).1
end Room

#print axioms Room.step
#print axioms Room.prefixGrade
end GapStudy.ThreeSort.Local.Obj.BLBMS
