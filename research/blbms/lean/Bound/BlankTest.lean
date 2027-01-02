import Bound.CopyStep
/-! The blank case, including every finite successful special expansion. -/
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

theorem copyEnd (m : UpTo a z) (k : Admits a) (r : HeadEnd 𝔸 P₁ i₁)
    (w : Grade t₀ (Ask g) 3 P₁ a O)
    (t : EntryPoint (Ask g) (baseLabel t₀ O (tip 𝔸 P₁)) a)
    (f : Series 𝔸 (RepeatCut 𝔸 P₁ i₁) P₁ P₂) :
    Live D G (word 𝔸 P₂) := by
  have s := (R₀.ranked m k w).1
  obtain ⟨h,b,h',l⟩ := w
  rw [baseLabel,l _ (r.tipLive s)] at t
  have u := R₀.reach m
  have B : Copies t₀ (Ask g) P₁ (label t₀ P₁ a h) a P₁ :=
    ⟨h,b,h',⟨_,r⟩,rfl,fun _ v y => ⟨v,y,rfl⟩⟩
  obtain ⟨j,_,j',_⟩ := seriesInduct R₀.numbers f
    (copies_plain R₀.numbers R₀.table u (Scope.lower u b) P₁) B
    (fun _ _ => R₀.copyStep m k r (h'.grade t₀) t)
  exact R₀.member m k (j'.grade t₀)

theorem predecessorEdge (m : UpTo a z) (k : Admits a)
    (w : Grade t₀ (Ask g) 3 P₁ a O)
    (l : e₁=word 𝔸 P₁ ∨ M.pred _root_.BLBMS.Number.edgeIndex (word 𝔸 P₁) e₁) :
    Live D G e₁ := by
  rcases l with rfl|j
  · exact R₀.member m k w
  exact (R₀.closed.step _).mp (R₀.member m k w) _ j

theorem blankTest (m : UpTo b z) : WordTest t₀ G (Ask g) .blank b := by
  apply WordTest.ofLabels
  intro p h _ v l r
  apply (R₀.closed.step _).mpr
  intro y j
  rcases blankEdge 𝔸 l.1.1 v j with d|⟨q,t,u⟩
  · exact (R₀.closed.step _).mpr fun i e => (d i e).elim
  have e := label_end t₀ p b h
  obtain ⟨c,_,n,k,w⟩ := R₀.predecessor m l e r t
  rcases u with a|⟨x,i,a,f,g',s,G',rfl⟩
  · exact R₀.predecessorEdge n k w a
  have qt := (previousRead 𝔸 t).1
  have ax := readLive 𝔸 qt a
  have fx := readHead 𝔸 qt f
  have E := (l.2.2 _ ax fx).2.2 i
  obtain ⟨u',v'⟩ := readBlock 𝔸 (readOk 𝔸 qt).2 a f
  have ok' := (readOk 𝔸 u').2
  have y' := readBackHead 𝔸 u' (last_live 𝔸 _ _ ok' v') f
  have k' := readPointer 𝔸 u' y'
  have H : HeadEnd 𝔸 (block 𝔸 q x) x := ⟨v',y',mt k'.2.2.2.mpr g'⟩
  rw [(readPointer 𝔸 qt f).1,k'.1,←headSite 𝔸 y',H.base ok'] at E
  exact R₀.copyEnd (m.trans R₀.ordinal (l.1.upto e ax)) (l.1.admissibleAt ax) H
    (R₀.whole n k w a f) E G'
end Room

#print axioms Room.blankTest
end GapStudy.ThreeSort.Local.Obj.BLBMS
