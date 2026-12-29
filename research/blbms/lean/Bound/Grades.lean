import Bound.Restriction
/-! Qualification is asked about a numerical reading and a table
of earlier labels. Different tables may give the same valuation. -/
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


noncomputable def board (p : M.N) (h : Obj D) := pair (natObj D p) h

theorem board_eq : board P₁ h = board P₂ k ↔ P₁ = P₂ ∧ h = k := by
  constructor
  · intro e
    have v := pair_injective e
    exact ⟨nat_inj D v.1,v.2⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem board_low (a : Admits b) (m : before h b) (i : M.N) :
    before (board i h) b := a.pack (a.lt (nat_mem _ _)) m

theorem tail_low (i : M.N) (h : Obj D) : before h (board i h) :=
  (before_pair _ _).2

def Registered (Δ : Oracle D) (n : ℕ) (p : M.N) (b h : Obj D) :=
  ∃ x, before x b ∧ x = board p h ∧ Δ b (tag D n) x

theorem registered_iff :
    Registered Δ n P₁ b h ↔ before (board P₁ h) b ∧ Δ b (tag D n) (board P₁ h) := by
  unfold Registered
  simp

def Grade (t : History.TrueArithmetic M) (Δ : Oracle D) (n : ℕ)
    (p : M.N) (b : Obj D) (O : M.N → Obj D) :=
  ∃ h, before h b ∧ Registered Δ n p b h ∧ Agrees t p O (label t p b h)

def EarlierGrades (t : History.TrueArithmetic M) (Δ : Oracle D) (p : M.N) (O : M.N → Obj D) :=
  ∀ e, live (world D t) p e → ¬last (world D t) p e →
    Grade t Δ 3 (trim (world D t) p e) (O e) O

def Valid (t : History.TrueArithmetic M) (G : Obj D) (Δ : Oracle D) (p : M.N) (O : M.N → Obj D) :=
  Legal t Δ p O ∧ mem (natObj D (word (world D t) p)) G ∧ EarlierGrades t Δ p O

def Obligation (t : History.TrueArithmetic M) (G : Obj D) (Δ : Oracle D) (b x : Obj D) :=
  ∃ p, ∃ h, before h x ∧ x = board p h ∧ Valid t G Δ p (label t p b h)

theorem obligation_iff :
    Obligation t₀ G Δ b (board P₁ h) ↔ Valid t₀ G Δ P₁ (label t₀ P₁ b h) := by
  constructor
  · rintro ⟨p,k,_,e,w⟩
    obtain ⟨rfl,rfl⟩ := board_eq.mp e
    exact w
  exact fun u => ⟨_,_,tail_low _ _,rfl,u⟩

theorem Grade.congr (h : Grade t₀ Δ n P₁ b O) (e : Agrees t₀ P₁ O O') :
    Grade t₀ Δ n P₁ b O' := by
  obtain ⟨v,r,s,d⟩ := h
  exact ⟨_,r,s,e.symm.trans d⟩

theorem Grade.end_eq (h : Grade t₀ Δ n P₁ b O) (s : ok 𝔸 P₁)
    (u : last 𝔸 P₁ e₁) : O e₁ = b := by
  obtain ⟨v,_,_,d⟩ := h
  exact (d _ (last_live 𝔸 _ _ s u)).trans (label_last u)

theorem Registered.grade (h' : Registered Δ n P₁ b h) (t : History.TrueArithmetic M) :
    Grade t Δ n P₁ b (label t P₁ b h) :=
  ⟨h,Obj.trans (tail_low _ _) (registered_iff.mp h').1,h',Agrees.refl _ _ _⟩

theorem board_test (d : Numerical W) (l : Refers W τ u) (n : NRead W τ ξ)
    (k : Refers W τ v) :
    Testable W τ (fun x => u x = board (ξ x) (v x)) := NRead.shared d l n k

theorem registered_test (d : Numerical W) (s : Platform W τ δ) (l : NRead W τ ξ)
    (a : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Registered (δ x) n (ξ x) (u x) (v x)) := by
  unfold Registered
  repeat' first | apply board_test d | graph_step

theorem grade_test (d : Numerical W) (s : Platform W τ δ) (l : NRead W τ ξ)
    (a : Refers W τ u) (m : NRead W τ η) (b : Refers W τ v) (k : Refers W τ w) :
    Testable W τ (fun x => Grade t₀ (δ x) n (ξ x) (u x)
      (label t₀ (η x) (v x) (w x))) := by
  unfold Grade
  repeat' first | apply registered_test d | apply agrees_test d | graph_step

theorem earlierGrades_test (d : Numerical W) (s : Platform W τ δ) (l : NRead W τ ξ)
    (a : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => EarlierGrades t₀ (δ x) (ξ x) (label t₀ (ξ x) (u x) (v x))) := by
  unfold EarlierGrades
  repeat' first | label_step | apply grade_test d | graph_step

theorem valid_test (d : Numerical W) (s : Platform W τ δ) (r : Refers W τ w)
    (l : NRead W τ ξ) (a : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Valid t₀ (w x) (δ x) (ξ x) (label t₀ (ξ x) (u x) (v x))) := by
  unfold Valid
  repeat' first | apply legal_test d | apply earlierGrades_test d | graph_step

theorem obligation_test (d : Numerical W) (s : Platform W τ δ) (r : Refers W τ w)
    (a : Refers W τ u) (h : Refers W τ v) :
    Testable W τ (fun x => Obligation t₀ (w x) (δ x) (u x) (v x)) := by
  unfold Obligation
  repeat' first | apply board_test d | apply valid_test d | graph_step

#print axioms obligation_test
end GapStudy.ThreeSort.Local.Obj.BLBMS
