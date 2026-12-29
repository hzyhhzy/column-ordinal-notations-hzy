import Bound.PlaceTable
import Bound.BareHigh
/-! Completing a compatible supply to a legal substitution. -/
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


theorem Available.stored (a : Available t₀ Δ d₁ H₁ O O') (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (r : Ranked t₀ P₁ O) (e : EndsAt t₀ P₁ O b) :
    ∃ c, UpTo c b ∧ Storable t₀ H₁ c O' := by
  have v := r.upto e (fitCut 𝔸 f).1
  rcases a with ⟨_,j⟩|⟨_,c,u,k,_⟩
  · exact ⟨_,v,j.storable⟩
  exact ⟨c,.inl (v.lower (r.endAdmit e).ord u),k.storable⟩

omit [OrderedBasis D] in
theorem AgreeOn.moveKept (n : AgreeOn t₀ d₁ P₂ D.B.zero O₁ O₂)
    (f : fit 𝔸 d₁ P₁ H₁ P₂) (k : Kept t₀ d₁ P₁ O O₁) : Kept t₀ d₁ P₁ O O₂ :=
  fun _ l t => (k _ l t).trans (n _ ⟨fitLive 𝔸 f t l,partPush 𝔸 f l t⟩)

omit [OrderedBasis D] in
theorem AgreeOn.supply (n : AgreeOn t₀ d₁ P₂ D.B.zero O₁ O₂)
    (f : fit 𝔸 d₁ P₁ H₁ P₂) : Agrees t₀ H₁ O₁ O₂ :=
  fun _ l => n _ ⟨readLive 𝔸 (fitRead 𝔸 f) l,partFeed 𝔸 f l⟩

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem mergeTables (m : UpTo b z) (w : before h b) (s : W.has c) (j : before k c)
    (f : fit 𝔸 d₁ P₁ H₁ P₂) (l : Legal t₀ (Ask g) P₁ (label t₀ P₁ b h))
    (r : Legal t₀ (Ask g) H₁ (label t₀ H₁ c k))
    (a : Available t₀ (Ask g) d₁ H₁ (label t₀ P₁ b h) (label t₀ H₁ c k))
    (v : AgreesBefore t₀ d₁ P₁ (label t₀ P₁ b h) (label t₀ H₁ c k)) :
    ∃ u, before u b ∧ Legal t₀ (Ask g) P₂ (label t₀ P₂ b u) ∧
      Kept t₀ d₁ P₁ (label t₀ P₁ b h) (label t₀ P₂ b u) ∧
      Agrees t₀ H₁ (label t₀ H₁ c k) (label t₀ P₂ b u) := by
  obtain ⟨V,J,y⟩ := assignPlaced f a v l r
  have b' := R₀.reach m
  have e := label_end t₀ P₁ b h
  have t := l.1.endAdmit e
  have L := J.layer R₀ m e
  have p := placed_local (t₀:=t₀) R₀.numbers b' (Scope.lower b' w) s (Scope.lower s j) d₁ P₁ H₁ P₂
  obtain ⟨u,z,q⟩ := savePlaced R₀.numbers t b' f (J.kept.ends f e) L.1 y p
  obtain ⟨i,n,d,o⟩ := R₀.fill m t z f (L.congr q)
  exact ⟨i,n,d,o.moveKept f (q.moveKept f J.kept),
    ((placedAgreement y).2.trans (q.supply f)).trans (o.supply f)⟩

theorem merge (m : UpTo b z) (w : Storable t₀ P₁ b O) (f : fit 𝔸 d₁ P₁ H₁ P₂)
    (l : Legal t₀ (Ask g) P₁ O) (r : Legal t₀ (Ask g) H₁ O')
    (a : Available t₀ (Ask g) d₁ H₁ O O') (v : AgreesBefore t₀ d₁ P₁ O O') :
    ∃ u, before u b ∧ Legal t₀ (Ask g) P₂ (label t₀ P₂ b u) ∧
      Kept t₀ d₁ P₁ O (label t₀ P₂ b u) ∧ Agrees t₀ H₁ O' (label t₀ P₂ b u) := by
  obtain ⟨c,s,k,j,o⟩ := a.stored f l.1 (w.ends l.1.1)
  obtain ⟨h,y,i⟩ := w
  obtain ⟨u,x,d,t,p⟩ := R₀.mergeTables m y (R₀.reach (m.trans R₀.ordinal s)) j f
    (l.congr i) (r.congr o) (a.congr f i o) (v.congr f i o)
  exact ⟨u,x,d,t.congr f i.symm (.refl _ _ _),o.trans p⟩

theorem splice (m : UpTo b z) (t : Admits b) (w : Grade t₀ (Ask g) 3 P₁ b O)
    (f : fit 𝔸 d₁ P₁ H₁ P₂) (r : Legal t₀ (Ask g) H₁ O')
    (a : Available t₀ (Ask g) d₁ H₁ O O') (v : AgreesBefore t₀ d₁ P₁ O O') :
    ∃ U, Grade t₀ (Ask g) 3 P₂ b U ∧ Kept t₀ d₁ P₁ O U ∧ Agrees t₀ H₁ O' U := by
  obtain ⟨u,x,d,y,i⟩ := R₀.merge m w.storable f (R₀.checked m t w) r a v
  exact ⟨_,R₀.step m t w ⟨d,_,_,f,y,a.congr f (.refl _ _ _) i⟩
    ⟨u,x,.refl _ _ _⟩,y,i⟩

end Room

#print axioms Room.splice
end GapStudy.ThreeSort.Local.Obj.BLBMS
