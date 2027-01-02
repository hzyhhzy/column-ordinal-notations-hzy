import Bound.Trials
/-! A supply query specifies the required reading and a partial
assignment. In particular it can constrain the last event. -/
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


def Fulfills (t : History.TrueArithmetic M) (p : M.N) (l : Obj D) (O : M.N → Obj D) :=
  ∀ e, ∀ y, before y l → At l (natObj D e) y → live (world D t) p e ∧ O e = y

theorem Fulfills.at_key (u : Fulfills t₀ P₁ k O) (h : At k (natObj D e₁) y) :
    live 𝔸 P₁ e₁ ∧ O e₁ = y := u _ _ h.bounds.2 h

theorem Fulfills.congr (u : Fulfills t₀ P₁ k O) (h : Agrees t₀ P₁ O O') :
    Fulfills t₀ P₁ k O' := by
  intro e y s p
  obtain ⟨w,d⟩ := u e y s p
  exact ⟨w,(h e w).symm.trans d⟩

def Query (t : History.TrueArithmetic M) (q b x : Obj D) :=
  ∃ p, ∃ l, before l q ∧ q=board p l ∧
    ∃ h, before h x ∧ x=board p h ∧ Fulfills t p l (label t p b h)

theorem query_iff :
    Query t₀ (board P₁ k) b x ↔
      ∃ h, x=board P₁ h ∧ Fulfills t₀ P₁ k (label t₀ P₁ b h) := by
  constructor
  · rintro ⟨p,l,_,j,h,_,u,v⟩
    obtain ⟨rfl,rfl⟩ := board_eq.mp j
    exact ⟨_,u,v⟩
  rintro ⟨h,rfl,t⟩
  exact ⟨_,_,tail_low _ _,rfl,_,tail_low _ _,rfl,t⟩

theorem fulfills_test (d : Numerical W) (l : NRead W τ ξ) (m : Refers W τ u)
    (a : Refers W τ v) (h : Refers W τ w) :
    Testable W τ (fun x => Fulfills t₀ (ξ x) (u x) (label t₀ (ξ x) (v x) (w x))) := by
  unfold Fulfills
  repeat' val_step

theorem query_test (W : Scope D) (t : History.TrueArithmetic M) : Controlled W (Query t) := by
  intro X τ u v w d l a m
  unfold Query
  repeat' first | apply board_test d | apply fulfills_test d | graph_step

def engine (W : Scope D) (t : History.TrueArithmetic M) : Engine W :=
  machine (query_test W t)

theorem engine_static (W : Scope D) (t : History.TrueArithmetic M) : Equipped (engine W t) :=
  equipped (query_test W t)

def layout (W : Scope D) (t : History.TrueArithmetic M) : Recipe W :=
  (play W t).recipe (engine W t)

theorem builds (W : Scope D) (t : History.TrueArithmetic M) :
    Implements (layout W t) (engine W t) := (play W t).implements _

theorem offer_grade (a' : Admits a) (s : mem a b)
    (h : Grade t₀ Δ 3 P₁ a O) (v : Fulfills t₀ P₁ k O) :
    ∃ x, Offer (Query t₀) Δ b (board P₁ k) x := by
  obtain ⟨f,_,m,d⟩ := h
  obtain ⟨p,n⟩ := registered_iff.mp m
  exact ⟨_,offer_iff.mpr ⟨a',s,p,n,query_iff.mpr ⟨_,rfl,v.congr d⟩⟩⟩

theorem read_offer (v : Offer (Query t₀) Δ b (board P₁ k) x) :
    ∃ a h, x=pair a (board P₁ h) ∧ Admits a ∧ mem a b ∧ Registered Δ 3 P₁ a h ∧
      Fulfills t₀ P₁ k (label t₀ P₁ a h) := by
  obtain ⟨a,_,u,_,rfl,e,r,s,d,q⟩ := v
  obtain ⟨h,rfl,m⟩ := query_iff.mp q
  exact ⟨_,_,rfl,e,r,registered_iff.mpr ⟨s,d⟩,m⟩

#print axioms builds
end GapStudy.ThreeSort.Local.Obj.BLBMS
