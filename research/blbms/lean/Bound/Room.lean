import Bound.Queries
import Bound.Transfer
/-! The structure in which the progression argument runs. A closed
set is arbitrary and need not be the externally well-founded part. -/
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


def UpTo (b z : Obj D) := mem b z ∨ b=z

omit [OrderedBasis D] in
theorem UpTo.lower (l : UpTo b z) (s : Ordinal z) (m : mem a b) : mem a z :=
  l.elim (fun h => s.1 _ h _ m) fun e => e ▸ m

omit [OrderedBasis D] in
theorem UpTo.trans (l : UpTo b z) (s : Ordinal z) (m : UpTo a b) : UpTo a z :=
  m.elim (fun t => .inl (l.lower s t)) fun e => e.symm ▸ l

structure Room (W : Scope D) (t : History.TrueArithmetic M) (G g z : Obj D) : Prop
    extends Grounded (engine W t) g z where
  closed : Closed W G
  records : (layout W t).Records G z g

theorem setup (t : History.TrueArithmetic M) (d : Prepared W 1 K) (h : Closed W G) :
    ∃ g z, Room W t G g z ∧ mem (ordinal K) z ∧
      ∀ x, mem x (ordinal K) → ∃ p a, mem x p ∧ Candidate (Ask g) (ordinal K) z p a := by
  obtain ⟨g,z,c,r,s⟩ := (builds W t).points d h.set h.naturals
  exact ⟨g,z,⟨r.grounded (builds W t),h,r.records⟩,
    r.limit.ord.1 _ r.stable.2.2.1 _ r.stable.2.1,s⟩

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem reach (m : UpTo b z) : W.has b :=
  m.elim (Scope.down R₀.here) fun e => e.symm ▸ R₀.here

theorem ground (m : UpTo b z) : Grounded (engine W t₀) g b :=
  m.elim R₀.toGrounded.down fun e => e.symm ▸ R₀.toGrounded

theorem spot (m : UpTo b z) (l : Admits p) (k : Admits b) (v : mem p b) :
    Point (engine W t₀) g p b := ⟨R₀.ground m,l,k,v⟩

theorem ask (m : UpTo b z) (a : before x b) (i : n=1 ∨ n=3) :
    Ask g b (tag D n) x ↔ Safe b (Obligation t₀ G (Window g b (tag D n)) b)
      (Trial t₀ (Window g b (tag D n)) b) x :=
  (play W t₀).qualify (E:=engine W t₀) R₀.records m a i

theorem postQuery (m : UpTo b z) (a : before (board P₁ k) b) :
    Ask g b (tag D 2) (board P₁ k) ↔
      ∃ h, Registered (Ask g) 1 P₁ b h ∧ Fulfills t₀ P₁ k (label t₀ P₁ b h) := by
  refine ((play W t₀).post (E:=engine W t₀) R₀.records m a).trans ?_
  constructor
  · rintro ⟨x,u,v,d⟩
    obtain ⟨h,rfl,t⟩ := query_iff.mp d
    exact ⟨h,registered_iff.mpr ⟨u,v⟩,t⟩
  rintro ⟨h,s,p⟩
  obtain ⟨u,v⟩ := registered_iff.mp s
  exact ⟨_,u,v,query_iff.mpr ⟨_,rfl,p⟩⟩

end Room

#print axioms setup
#print axioms Room.ask
end GapStudy.ThreeSort.Local.Obj.BLBMS
