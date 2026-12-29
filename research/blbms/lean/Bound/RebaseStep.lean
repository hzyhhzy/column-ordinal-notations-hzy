import Bound.Rebase
/-! The same witnessing table can be read at the other endpoint after every trial. -/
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


theorem HeadEnd.enough (h : HeadEnd 𝔸 P₁ i₁) (u : ok 𝔸 P₁)
    (k : 0 < n) : Enough t₀ D n P₁ := by
  refine ⟨k,?_⟩
  intro i l s
  obtain rfl := slotInject 𝔸 (lastUnique 𝔸 u l h.1)
  exact (h.2.2 s).elim

theorem Rebase.change (r : Rebase t₀ Δ n a b P₁ h)
    (l : Ranked t₀ P₁ (label t₀ P₁ a h)) (u : Admits b) :
    Change t₀ Δ P₁ (label t₀ P₁ a h) (label t₀ P₁ b h) a b := by
  obtain ⟨⟨i,t⟩,_,s⟩ := r
  exact ⟨⟨_,t.head⟩,label_end _ _ _ _, label_end _ _ _ _,l.prior b,u,s⟩

theorem post_index (e : n=1 ∨ n=3) (k : Available t₀ (Window g b (tag D n)) d₁ H₁ O O')
    (l : EndsAt t₀ P₁ O b) (j : post 𝔸 d₁) (t : last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d₁))) :
    n=3 := by
  rcases e with rfl|e
  · exact (window_earlier (k.resolve_right fun w => w.1 j).2 (l _ t)).elim
  exact e

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem rebaseStep (u : UpTo a z) (v : UpTo b z) (l : Admits a) (m : Admits b)
    (e : n=1 ∨ n=3) (f : n=3 → Restore t₀ (Ask g) b a)
    (w : before k b) (r : Rebase t₀ (Ask g) n a b P₁ h)
    (s : Substitute t₀ (Window g b (tag D n)) P₁ P₂
      (label t₀ P₁ b h) (label t₀ P₂ b k)) : Rebase t₀ (Ask g) n a b P₂ k := by
  obtain ⟨i,t⟩ := r.1
  obtain ⟨Q,d,p,F,K,H⟩ := s
  have y := t.image F
  have z := post_index e H (label_end t₀ P₁ b h)
  have D₀ := R₀.checked u l r.2.1
  have C := r.change D₀.1 m
  have N : 0 < n := e.elim (by rintro rfl; decide) (by rintro rfl; decide)
  have V := window_view g b n
  have A := V.legal (y.head.enough Q.1.1 N) (label_end _ _ _ _) Q
  have B := V.available F (C.ranked D₀) (label_end _ _ _ _) N
    (fun i j => by rw [z i j]; decide) H
  have S := (C.back D₀.1.1 l).reflect (C.ranked D₀) A F K B (A.1.prior a)
    (label_end _ _ _ _) (fun i j => f (z i j))
  have L := label_local (t₀:=t₀) R₀.numbers (R₀.reach u)
    (Scope.lower (R₀.reach v) w) P₂
  refine ⟨⟨_,y⟩,R₀.step u l r.2.1 S
    (S.1.1.save (label_end _ _ _ _) R₀.numbers (R₀.reach u) L),?_⟩
  rw [←(K.change F C.old.symm (A.1.prior a) C.left (label_end _ _ _ _)).tip_eq F]
  exact r.2.2
end Room

#print axioms Room.rebaseStep
end GapStudy.ThreeSort.Local.Obj.BLBMS
