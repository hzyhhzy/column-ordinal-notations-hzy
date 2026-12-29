import Bound.SeedTest
/-! Induction over all starting graphs in the interpreted arithmetic. -/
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


theorem slot_shape {A : World} {i j : A.N} (r : NextSlot A i j) :
    ∃ σ : Ending, σ.onFrame A i := by
  rcases r.2.2 with e|e
  · exact ⟨.close,e⟩
  exact ⟨.simple,e⟩

def SupplyPairs (Δ : Oracle D) (x z : Obj D) :=
  ∀ y, mem y x → ∃ a b, mem y a ∧ Candidate Δ x z a b

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem plant (m : mem x z) (v : Candidate (Ask g) x z a b)
    (u : NextSlot 𝔸 (seedFrame 𝔸 n₁) P₁)
    (h : Grade t₀ (Ask g) 3 P₁ a O) (p : Paired t₀ (Ask g) x z P₁ O) :
    Planted t₀ (Ask g) x z n₁ := by
  obtain ⟨σ,g'⟩ := slot_shape u
  obtain ⟨w,⟨i,j⟩,_⟩ := u
  have t := v.2.2.2.1
  have y : UpTo b z := .inl (R₀.ordinal.1 _ m _ t)
  obtain ⟨U,r,l⟩ := R₀.growSeed y v.2.1 v.1 v.2.2.1 h p (seedSparse 𝔸 n₁)
    j (fun _ _ => ⟨w,v⟩) g'
  exact planted_mk t v.2.1 r l

theorem plantZero (m : mem x z) (a' : Admits x) (y : SupplyPairs (Ask g) x z) :
    Planted t₀ (Ask g) x z D.B.zero := by
  obtain ⟨a,b,_,v⟩ := y _ a'.2
  have h := R₀.ordinal.1 _ m _ v.2.2.2.1
  have n : UpTo a z := .inl (R₀.ordinal.1 _ h _ v.2.2.1)
  obtain ⟨q,u,l⟩ := seedZero 𝔸
  obtain ⟨i,k⟩ := u.2.1
  have j := (previousRead 𝔸 k).1
  have t := (emptyData 𝔸).mp u.1
  let O := label t₀ q a (tag D 0)
  have E : EndsAt t₀ q O a := label_end _ _ _ _
  have F : ∀ i, live 𝔸 q i → last 𝔸 q i := fun i s => (l i s).symm ▸ t
  have H : Ranked t₀ q O := by
    refine ⟨(readOk 𝔸 j).2,fun i w => (E i (F i w)).symm ▸ v.1,?_⟩
    intro i w j t e
    exact (earlierNe 𝔸 e ((l i w).trans (l j t).symm)).elim
  have B : Paired t₀ (Ask g) x z q O :=
    fun _ w => (noStart 𝔸 (l _ w).symm).elim
  have L := R₀.sparseLegal n (sparse_read (seedSparse 𝔸 _) j) H E B
  have s : Storable t₀ q a O := ⟨_,v.1.lt (tag_mem D 0),.refl _ _ _⟩
  exact R₀.plant m v u (R₀.append n v.1 .blank s u.1 L (fun _ l' k' => (k' (F _ l')).elim)) B

theorem plantSucc (m : mem x z) (y : SupplyPairs (Ask g) x z)
    (r : Planted t₀ (Ask g) x z n₁) : Planted t₀ (Ask g) x z (D.B.succ n₁) := by
  obtain ⟨c,w,a',h,_,t,P⟩ := r
  obtain ⟨a,b,k,v⟩ := y _ w
  have l := R₀.ordinal.1 _ m _ v.2.2.2.1
  have n : UpTo a z := .inl (R₀.ordinal.1 _ l _ v.2.2.1)
  obtain ⟨q,u,j⟩ := seedSucc 𝔸 n₁
  obtain ⟨i,d⟩ := u.2.1
  have s := sparse_read (seedSparse 𝔸 _) (previousRead 𝔸 d).1
  obtain ⟨_,g',p⟩ := R₀.growSeed (σ:=.blank) n v.1 a' k (t.grade t₀) P s j
    (fun _ e => (noStart 𝔸 e.symm).elim) u.1
  exact R₀.plant m v u g' p

theorem allSeeds (m : mem x z) (a' : Admits x) (y : SupplyPairs (Ask g) x z) :
    ∀ n, Planted t₀ (Ask g) x z n :=
  internal_induct R₀.numbers (planted_plain R₀.numbers R₀.table (Scope.down R₀.here m) R₀.here)
    (R₀.plantZero m a' y) (fun _ => R₀.plantSucc m y)
end Room

#print axioms Room.allSeeds
end GapStudy.ThreeSort.Local.Obj.BLBMS
