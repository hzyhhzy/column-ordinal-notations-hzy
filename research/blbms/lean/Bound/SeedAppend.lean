import Bound.SeedTable
/-! Adjoin a seed event, retaining the candidate condition on all previous slots. -/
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


theorem sparse_base {A : World} {p q i : A.N} (s : Sparse A p) (j : previous A p q (slotE A i))
    (m : emptyEnd A q) : last A q (startE A (siteOf A p i)) := by
  obtain ⟨r,e⟩ := previousRead A j
  obtain ⟨u,v⟩ := readOk A r
  have h := (emptyData A).mp m
  have b := last_live A _ _ u e
  have c := last_live A _ _ v h
  have d := (previousLive A j).mpr ⟨liveSite A b,slotBefore A (p:=p) (x:=i)⟩
  obtain ⟨x,l⟩ := (previousLive A j).mp c
  rcases s.1 i b _ x l with a|t
  · rw [←a]; exact h
  exact (beforeLast v c d ((readOrder A r c d).mp t) h).elim

theorem Paired.grow (r : Paired t₀ Δ x z P₁ O) (j : previous 𝔸 P₂ P₁ e₁)
    (f : ∀ i, slotE 𝔸 i=e₁ → Candidate Δ x z
      (baseLabel t₀ O (siteOf 𝔸 P₂ i)) (atLabel t₀ O i)) :
    Paired t₀ Δ x z P₂ O := by
  intro i l
  obtain ⟨k,t⟩ := previousRead 𝔸 j
  rcases lastCases 𝔸 (readOk 𝔸 k).1 t l with g|g
  · exact f _ g
  have u := (previousLive 𝔸 j).mpr ⟨l,g⟩
  rw [readSite 𝔸 k u]
  exact r _ u

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem growSeed (m : UpTo b z) (v : Admits b) (a' : Admits a) (u : mem a b)
    (g' : Grade t₀ (Ask g) 3 P₁ a O) (p : Paired t₀ (Ask g) x z P₁ O)
    (s : Sparse 𝔸 P₂) (j : previous 𝔸 P₂ P₁ e₁)
    (f : ∀ i, slotE 𝔸 i=e₁ → emptyEnd 𝔸 P₁ ∧ Candidate (Ask g) x z a b)
    {σ : Ending} (c : σ.onFrame 𝔸 P₂) :
    ∃ U, Grade t₀ (Ask g) 3 P₂ b U ∧ Paired t₀ (Ask g) x z P₂ U := by
  obtain ⟨h,l,k⟩ := R₀.growTable m v a' u g' j
  have g₁ := g'.congr k
  have n : UpTo a z := .inl (m.lower R₀.ordinal u)
  have t := R₀.ranked n a' g₁
  have e := label_end t₀ P₂ b h
  have q := t.grow (g₁.ends t.1) v u j e
  have y : Paired t₀ (Ask g) x z P₂ (label t₀ P₂ b h) := by
    refine (p.congr k).grow j ?_
    intro i d
    obtain ⟨B,C⟩ := f i d
    have M : previous 𝔸 P₂ P₁ (slotE 𝔸 i) := d.symm ▸ j
    have J := sparse_base s M B
    rw [baseLabel,atLabel,g₁.end_eq t.1 J,e _ (previousRead 𝔸 M).2]
    exact C
  have R := R₀.sparseLegal m s q e y
  exact ⟨_,R₀.append m v σ ⟨h,l,.refl _ _ _⟩ c R (R₀.earlierOfPrevious n a' g₁ j),y⟩
end Room

#print axioms Room.growSeed
end GapStudy.ThreeSort.Local.Obj.BLBMS
