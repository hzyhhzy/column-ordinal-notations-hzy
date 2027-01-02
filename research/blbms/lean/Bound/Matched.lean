import Bound.Assemble
/-! Assemble two tables related by the same change of base. -/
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

variable {B₁ B₂ Z₀ : Obj D → Obj D → Prop} {A₁ A₂ : M.N → Obj D → Prop}
    {B₀ : M.N → Prop}


theorem make_maps (J : Shift E g p a q b r) (v : Equipped E)
    (u₁ : LocalTable W A₁) (u₂ : LocalTable W A₂)
    (s : PartialFn A₁) (t : PartialFn A₂)
    (dom : ∀ i, (∃ x, A₁ i x) ↔ ∃ y, A₂ i y)
    (n : BoundedKeys A₁)
    (link : ∀ i x y, A₁ i x → A₂ i y → Maps g p a q b r x y) :
    ∃ h k, Maps g p a q b r h k ∧ Exact h A₁ ∧ Exact k A₂ := by
  have m := Scope.down J.left.here J.left.gap
  have w : W.has r := J.start.elim (Scope.lower m) (fun e => e.symm ▸ m)
  have e : LocalRelation W (Maps g p a q b r) := by
    intro X τ u v l k
    exact plain8 (F:=fun g p a q b r x y => Along (Ask g) p a (Ask g) q b r x y)
      (fun f => carry_test J.left.numbers (.full f)) (Mark.const J.left.table)
      (Mark.const m) (Mark.const J.left.here) (Mark.const (Scope.down J.right.here J.right.gap))
      (Mark.const J.right.here) (Mark.const w) l k
  have L : ∀ i x, A₁ i x → before x a := by
    intro i x l
    obtain ⟨y,k⟩ := (dom _).mp ⟨x,l⟩
    exact (Along.low (link _ _ _ l k)).1
  have R : ∀ i y, A₂ i y → before y b := by
    intro i y k
    obtain ⟨x,l⟩ := (dom _).mpr ⟨y,k⟩
    exact (Along.low (link _ _ _ l k)).2
  obtain ⟨h,k,_,_,o,f,b⟩ := make_tables J.left.numbers J.left.here J.right.here
    J.left.top J.right.top u₁ u₂ e s t L R dom n (J.tag_map 0)
    (fun i x y _ _ l t h => J.put v h (nat_mem _ i) (link i x y l t))
  exact ⟨h,k,o,f,b⟩

#print axioms make_maps
end GapStudy.ThreeSort.Local.Obj.BLBMS
