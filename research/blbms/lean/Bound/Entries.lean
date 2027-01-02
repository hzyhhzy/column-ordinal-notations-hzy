import Bound.Internal
/-! Bounded initial segments of a table. The set of inserted
pairs is an internal object even if its length is nonstandard. -/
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


def Exact (h : Obj D) (S : M.N → Obj D → Prop) :=
  ∀ i y, At h (natObj D i) y ↔ S i y

def BoundedKeys (S : M.N → Obj D → Prop) :=
  ∃ n, ∀ i y, S i y → M.pred lessIndex i n

def PartialFn (S : M.N → Obj D → Prop) :=
  ∀ ⦃i y z⦄, S i y → S i z → y=z

theorem Exact.lookup (e : Exact h A₁) (s : PartialFn A₁)
    (t : A₁ i₁ x) : Lookup h (natObj D i₁) x :=
  ⟨(e _ _).mpr t,fun _ _ u => s ((e _ _).mp u) t⟩

namespace Seen

theorem empty (a : Obj D) (S : M.N → Obj D → Prop) :
    Seen a S (natObj D D.B.zero) (tag D 0) :=
  fun _ _ _ _ => iff_of_false (fun k => nat_zero _ k) (fun k => nat_zero _ k.1)

theorem put (H₀ : Seen a A₁ (natObj D n₁) h) (s : PartialFn A₁) (k : A₁ n₁ x) :
    Seen a A₁ (natObj D (D.B.succ n₁)) (adj h (pair (natObj D n₁) x)) := by
  intro i m y l
  rw [entry_adj,H₀ _ m _ l,nat_succ]
  constructor
  · rintro (⟨t,v⟩|⟨rfl,rfl⟩)
    · exact ⟨.inl t,v⟩
    exact ⟨.inr rfl,by simpa only [getNat_nat] using k⟩
  rintro ⟨t|t,v⟩
  · exact .inl ⟨t,v⟩
  subst i
  rw [getNat_nat] at v
  exact .inr ⟨rfl,s v k⟩

theorem skip (H₀ : Seen a A₁ (natObj D n₁) h) (k : ∀ x, ¬A₁ n₁ x) :
    Seen a A₁ (natObj D (D.B.succ n₁)) h := by
  intro i m y l
  rw [H₀ _ m _ l,nat_succ]
  refine ⟨fun t => ⟨.inl t.1,t.2⟩,fun t => ⟨t.1.resolve_right ?_,t.2⟩⟩
  rintro rfl
  exact k y (by simpa only [getNat_nat] using t.2)

theorem entire (H₀ : Seen a A₁ (natObj D n₁) h) (l : before h a)
    (v : ∀ i y, A₁ i y → before y a)
    (w : ∀ i y, A₁ i y → M.pred lessIndex i n₁) : Exact h A₁ := by
  intro i y
  by_cases z : before y a
  · rw [H₀ _ (nat_mem _ _) _ z,getNat_nat,nat_lt]
    exact and_iff_right_of_imp (w _ _)
  exact iff_of_false (fun k => z (Obj.trans k.bounds.2 l)) (fun k => z (v _ _ k))

end Seen

def BuiltPair (a b : Obj D) (S T : M.N → Obj D → Prop) (R : Obj D → Obj D → Prop)
    (n : Obj D) :=
  ∃ h, before h a ∧ ∃ k, before k b ∧ R h k ∧ Seen a S n h ∧ Seen b T n k

theorem build_plain (d : Numerical W) (ha : W.has a) (hb : W.has b)
    (u : LocalTable W A₁) (v : LocalTable W A₂) (r : LocalRelation W Z₀) :
    Plain W (OneArg D) (BuiltPair a b A₁ A₂ Z₀) := by
  refine Plain.some (R:=fun n h => ∃ k, before k b ∧ Z₀ h k ∧ Seen a A₁ n h ∧ Seen b A₂ n k)
    true (Mark.const ha) ?_
  refine Plain.some (τ:=extra (OneArg D))
    (R:=fun x k => Z₀ x.2 k ∧ Seen a A₁ x.1 x.2 ∧ Seen b A₂ x.1 k)
    true (Mark.const hb) ?_
  have n := (Mark.id W).fst.fst
  have h := (Mark.snd W (OneArg D)).fst
  have k := Mark.snd W (extra (OneArg D))
  exact (r h k).and ((seen_plain d u ha n h).and (seen_plain d v hb n k))

#print axioms build_plain
end GapStudy.ThreeSort.Local.Obj.BLBMS
