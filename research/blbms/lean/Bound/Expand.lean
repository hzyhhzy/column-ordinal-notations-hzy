import Bound.ReadGrades
/-! Lift an arbitrary trial on a hidden reading and compare the two completions. -/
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


omit [OrderedBasis D] in
theorem Kept.hide (u : hidden 𝔸 P₁ P₂ i₁) (v : Kept t₀ d₁ P₁ O O') :
    Kept t₀ d₁ P₂ O O' := fun _ l j =>
  v _ (readLive 𝔸 (hideRead 𝔸 u).1 l) ((hideStays 𝔸 u).mpr j)

omit [OrderedBasis D] in
theorem AgreesBefore.expand (u : subread 𝔸 P₁ P₂) (f : fit 𝔸 d₁ P₂ H₁ H₂)
    (v : AgreesBefore t₀ d₁ P₂ O O') : AgreesBefore t₀ d₁ P₁ O O' := by
  intro i l t
  obtain ⟨h,m⟩ := readBefore u (fitCut 𝔸 f).1 l t
  exact v _ h m

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem expand (m : UpTo b z) (v : UpTo c z) (a : Admits b)
    (w : Grade t₀ (Ask g) 3 P₁ b O) (u : hidden 𝔸 P₁ P₂ i₁)
    (s : Substitute t₀ (Ask g) P₂ H₂ O O') (k : Storable t₀ H₂ c O') :
    ∃ p i U, hidden 𝔸 p H₂ i ∧ Grade t₀ (Ask g) 3 p b U ∧ Agrees t₀ H₂ U O' := by
  obtain ⟨l,d,h,f,t,y⟩ := s
  obtain ⟨p,o,j⟩ := fitExpand 𝔸 f u
  have q := (t.meets f).expand (hideRead 𝔸 u).1 f
  obtain ⟨U,G',n,x⟩ := R₀.splice m a w j (l.restrict (fitRead 𝔸 f)) y q
  have r := (R₀.checked m a G').restrict (hideRead 𝔸 o).1
  have e := k.ends l.1.1
  have B := Kept.support f (n.hide u) t x.symm
  have E : EndsAt t₀ H₂ U c := fun _ z' =>
    (B _ ⟨last_live 𝔸 _ _ l.1.1 z',chooseEnd 𝔸 f z'⟩).trans (e _ z')
  have L := R₀.reach v
  have K := G'.storable.restrict (hideRead 𝔸 o).1 r.1 E R₀.numbers (R₀.reach m) L
  exact ⟨p,_,U,o,G',legal_rigid f R₀.numbers L L K k r l B⟩

end Room

#print axioms Room.expand
end GapStudy.ThreeSort.Local.Obj.BLBMS
