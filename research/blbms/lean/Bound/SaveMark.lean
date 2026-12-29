import Bound.AgreeOn
/-! Store the interpolated mark below the original top. Repacking permits arbitrary unused entries in the input table. -/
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


def ExtraEntry (t : History.TrueArithmetic M) (d p n : M.N) (b h y : Obj D)
    (i : M.N) (v : Obj D) :=
  (i=slotE (world D t) n ∧ y=v) ∨
  (Active (world D t) d p n i ∧ ¬last (world D t) p i ∧ label t p b h i=v)

theorem extraEntry_test (d : Numerical W) (c : NRead W τ ξ)
    (p : NRead W τ η) (n : NRead W τ ζ) (m : Refers W τ u)
    (k : Refers W τ v) (s : Refers W τ w) (i : NRead W τ ξ₁) (r : Refers W τ u₁) :
    Testable W τ (fun x => ExtraEntry t₀ (ξ x) (η x) (ζ x) (u x) (v x) (w x) (ξ₁ x) (u₁ x)) := by
  unfold ExtraEntry Active chosen
  repeat' val_step

theorem extraEntry_local (d : Numerical W) (u : W.has b) (v : W.has h) (w : W.has y) :
    LocalTable W (ExtraEntry t₀ d₁ P₁ i₁ b h y) := by
  intro X τ i j l m
  exact plain5 (F:=fun b h y i v => ExtraEntry t₀ d₁ P₁ i₁ b h y (getNat i) v)
    (fun a k s i v => extraEntry_test d (.const d d₁) (.const d P₁) (.const d i₁)
      a k s (.number d i) v) (Mark.const u) (Mark.const v) (Mark.const w) l m

namespace Hole
variable (H₀ : Hole (world D t₀) d₁ P₁ i₁ i₂)
include H₀

theorem extraFn (y b h : Obj D) : PartialFn (ExtraEntry t₀ d₁ P₁ i₁ b h y) := by
  rintro i x z (⟨rfl,rfl⟩|⟨u,_,rfl⟩) p
  · rcases p with v|v
    · exact v.2
    exact (H₀.fresh v.1.slot.2).elim
  rcases p with ⟨rfl,_⟩|⟨_,_,rfl⟩
  · exact (H₀.fresh u.slot.2).elim
  rfl

theorem save (d : Numerical W) (a : Admits b) (u : W.has b) (v : before h b)
    (r : Increasing t₀ d₁ P₁ i₁ (label t₀ P₁ b h)) (t : mem y b) :
    ∃ k, before k b ∧ atLabel t₀ (label t₀ P₁ b k) i₁ = y ∧
    AgreeOn t₀ d₁ P₁ i₁ (label t₀ P₁ b h) (label t₀ P₁ b k) := by
  have L := H₀.extraFn y b h
  have e := label_end t₀ P₁ b h
  have p := extraEntry_local (d₁:=d₁) (P₁:=P₁) (i₁:=i₁) (t₀:=t₀)
    d u (Scope.lower u v) (Scope.down u t)
  obtain ⟨n,s⟩ := key_bound 𝔸 r.1
  have k : BoundedKeys (ExtraEntry t₀ d₁ P₁ i₁ b h y) := by
    refine ⟨n,?_⟩
    rintro i w (⟨rfl,_⟩|⟨m,_,_⟩)
    · exact s _ H₀.present
    exact s i m.1
  obtain ⟨x,m,g⟩ := make_table d u a p L (by
    rintro i _ (⟨_,rfl⟩|⟨l,c,rfl⟩)
    · exact Obj.earlier t
    exact Obj.earlier (r.below e l c)) k
  refine ⟨x,m,Stored.read ⟨beforeLast r.1 H₀.present H₀.later.1 H₀.left,
    g.lookup L (.inl ⟨rfl,rfl⟩)⟩,?_⟩
  intro i l
  by_cases w : last 𝔸 P₁ i
  · rw [label_last w,label_last w]
  exact (Stored.read ⟨w,g.lookup L (.inr ⟨l,w,rfl⟩)⟩).symm
end Hole

#print axioms Hole.save
end GapStudy.ThreeSort.Local.Obj.BLBMS
