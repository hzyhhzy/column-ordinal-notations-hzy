import Bound.SaveMark
/-! Internal induction fills one exposed star at a time. The assignments on the original skeleton are fixed throughout. -/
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


def Painted (t : History.TrueArithmetic M) (Δ : Oracle D) (d p n : M.N) (b h : Obj D) :=
  ∃ k, before k b ∧ Layer t Δ d p n (label t p b k) ∧
    AgreeOn t d p D.B.zero (label t p b h) (label t p b k)

theorem agreeOn_test (d : Numerical W) (c : NRead W τ ξ) (p : NRead W τ η) (n : NRead W τ ζ)
    (v₀ : Refers W τ u) (f : Refers W τ v) (k : Refers W τ w) :
    Testable W τ (fun x => AgreeOn t₀ (ξ x) (η x) (ζ x)
      (label t₀ (η x) (u x) (v x)) (label t₀ (η x) (u x) (w x))) := by
  unfold AgreeOn Active chosen
  repeat' val_step

theorem painted_test (d : Numerical W) (s : Platform W τ δ)
    (c : NRead W τ ξ) (p : NRead W τ η) (n : NRead W τ ζ) (l : Refers W τ u) (f : Refers W τ v) :
    Testable W τ (fun x => Painted t₀ (δ x) (ξ x) (η x) (ζ x) (u x) (v x)) := by
  unfold Painted
  refine Testable.exPrior l ?_
  exact (layer_test d s.fst c.fst p.fst n.fst l.fst (Refers.snd W τ)).and
    (agreeOn_test d c.fst p.fst (NRead.const d D.B.zero) l.fst f.fst (Refers.snd W τ))

theorem painted_plain (d : Numerical W) (f : W.has g) (m : W.has b) (r : W.has h) :
    Plain W (OneArg D) (fun x => Painted t₀ (Ask g) d₁ P₁ (getNat x) b h) :=
  plain4 (F:=fun g b h x => Painted t₀ (Ask g) d₁ P₁ (getNat x) b h)
    (fun v u w i => painted_test d (.full v) (.const d _) (.const d _) (.number d i) u w)
    (Mark.const f) (Mark.const m) (Mark.const r) (Mark.id W)

theorem Active.fromZero {A₀ : World} {d p n e : A₀.N} (u : Active A₀ d p A₀.raw.zero e) :
    Active A₀ d p n e :=
  ⟨u.1,((atZero A₀).mp u.2).imp_right Or.inl⟩

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem fill (m : UpTo b z) (a : Admits b) (v : before h b) (s : fit 𝔸 d₁ P₁ H₁ P₂)
    (L₀ : Layer t₀ (Ask g) d₁ P₂ D.B.zero (label t₀ P₂ b h)) :
    ∃ k, before k b ∧ Legal t₀ (Ask g) P₂ (label t₀ P₂ b k) ∧
    AgreeOn t₀ d₁ P₂ D.B.zero (label t₀ P₂ b h) (label t₀ P₂ b k) := by
  have p := R₀.reach m
  have t := painted_plain (t₀:=t₀) (d₁:=d₁) (P₁:=P₂) R₀.numbers R₀.table p (Scope.lower p v)
  have f : ∀ n, Painted t₀ (Ask g) d₁ P₂ n b h := by
    refine internal_induct R₀.numbers t ⟨h,v,L₀,fun _ _ => rfl⟩ ?_
    rintro n ⟨k,u,L,c⟩
    by_cases w : NeedSlot 𝔸 d₁ P₂ n
    · obtain ⟨j,H⟩ := Hole.exists_of s w.1 w.2
      have e := label_end t₀ P₂ b k
      obtain ⟨y,Y⟩ := H.interpolate R₀ m e L
      obtain ⟨f,l,o,U⟩ := H.save R₀.numbers a p u L.1 (H.beforeTop L Y e)
      have K := L.congr U
      have T := H.unchanged L Y U
      rw [←o] at T
      exact ⟨f,l,H.insert K T R₀ m (label_end _ _ _ _)
        (K.reach R₀.numbers R₀.table p (Scope.lower p l)),
        fun i x => (c _ x).trans (U i (Active.fromZero (A₀:=𝔸) x))⟩
    exact ⟨k,u,L.skip w,c⟩
  obtain ⟨k,l,q,r⟩ := f (size 𝔸 P₂)
  exact ⟨k,l,complete_iff.mp q,r⟩
end Room

#print axioms Room.fill
end GapStudy.ThreeSort.Local.Obj.BLBMS
