import Bound.View
/-! Only a star at the final position can require the post-query
of the current level. Earlier positions read strictly lower levels. -/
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


def Enough (t : History.TrueArithmetic M) (D : Basis M) [OrderedBasis D]
    (n : ℕ) (p : M.N) :=
  0 < n ∧ ∀ i, last (world D t) p (slotE (world D t) i) →
    markedAt (world D t) p i → 2 < n

theorem enough_full (t : History.TrueArithmetic M) (D : Basis M) [OrderedBasis D]
    (p : M.N) : Enough t D 3 p := ⟨by decide,fun _ _ _ => by decide⟩

namespace VisibleAt
variable (U₀ : VisibleAt Δ Θ b n)
include U₀

theorem legal (n₀ : Enough t₀ D n P₁) (s : EndsAt t₀ P₁ O b)
    (h : Legal t₀ Δ P₁ O) : Legal t₀ Θ P₁ O := by
  have ro := h.1
  have o := (ro.endAdmit s).ord
  refine ⟨ro,?_,?_⟩
  · intro i l e v m
    exact (U₀.runs n₀.1 (ro.upto s l) _).hull.mp (h.2.1 i l e v m)
  intro i l hi
  have d := h.2.2 i l hi
  have c := ro.upto s l
  have g := goalLive 𝔸 ro.1 l hi
  have k := liveSite 𝔸 l
  rw [headSite 𝔸 hi] at k
  have v := ro.ascend g k (goalBefore 𝔸 ro.1 l hi)
  have r := ro.base_lt l
  rw [headSite 𝔸 hi] at r
  have y := c.lower o ((ro.admissibleAt l).ord.1 _ r _ v)
  have p := earlier (ro.bases l hi)
  have a := U₀.runs n₀.1 (.inl y) (baseLabel t₀ O (parentOf 𝔸 P₁ i))
  have w := U₀.runs n₀.1 c (baseLabel t₀ O (ownerOf 𝔸 P₁ i))
  refine ⟨⟨(a.arc w p).mp d.1.1,?_⟩,?_,fun t => U₀.entry n₀.1 o c (d.2.2 t)⟩
  · intro j v u k e
    exact (a.along w p).mp (d.1.2 j v u k e)
  intro m
  apply U₀.strong n₀.1 y _ p (d.2.1 m)
  by_cases e : last 𝔸 P₁ (slotE 𝔸 i)
  · exact .inr ⟨s _ e,n₀.2 i e m⟩
  exact .inl (ro.below s l e)

theorem valid (n₀ : Enough t₀ D n P₁) (s : EndsAt t₀ P₁ O b)
    (h : Valid t₀ G Δ P₁ O) : Valid t₀ G Θ P₁ O :=
  ⟨U₀.legal n₀ s h.1,h.2.1,fun e v l =>
    U₀.grade (.inl (h.1.1.below s v l)) (h.2.2 e v l)⟩

end VisibleAt

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem current (m : UpTo b z) (a : Admits b) (k : n=1 ∨ n=3)
    (w : Enough t₀ D n P₁) (r : Registered (Ask g) n P₁ b h) :
    Valid t₀ G (Ask g) P₁ (label t₀ P₁ b h) := by
  obtain ⟨e,s⟩ := registered_iff.mp r
  have v := (R₀.ask m e k).mp s
  exact (window_view _ _ _).valid w (label_end _ _ _ _) (obligation_iff.mp (v.now a))

theorem valid (m : UpTo b z) (a : Admits b) (k : n=1 ∨ n=3)
    (w : Enough t₀ D n P₁) (r : Grade t₀ (Ask g) n P₁ b O) :
    Valid t₀ G (Ask g) P₁ O := by
  obtain ⟨f,_,u,j⟩ := r
  have v := R₀.current m a k w u
  refine ⟨v.1.congr j.symm,v.2.1,?_⟩
  intro e i l
  rw [j e i]
  exact (v.2.2 e i l).congr (j.symm.restrict (trimRead 𝔸 v.1.1.1 i))

theorem full (m : UpTo b z) (a : Admits b) (r : Grade t₀ (Ask g) 3 P₁ b O) :
    Valid t₀ G (Ask g) P₁ O := R₀.valid m a (.inr rfl) (enough_full _ _ _) r

theorem member (m : UpTo b z) (a : Admits b) (r : Grade t₀ (Ask g) 3 P₁ b O) :
    Live D G (word 𝔸 P₁) := (R₀.full m a r).2.1
end Room

#print axioms Room.member
end GapStudy.ThreeSort.Local.Obj.BLBMS
