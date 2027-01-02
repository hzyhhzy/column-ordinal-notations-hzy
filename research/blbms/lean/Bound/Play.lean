import Bound.Safety
/-! Four registration slots. The two qualification slots use the
same safety test with different windows. Slot two is an existential
query about the restricted (slot one) qualification. -/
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

structure Play (W : Scope D) where
  good : Obj D → Oracle D → Obj D → Obj D → Prop
  move : Oracle D → Obj D → Obj D → Obj D → Prop
  obligation : ∀ {X : Type} {τ : Input D X} {δ : X → Oracle D} {u v w : X → Obj D},
    Numerical W → Platform W τ δ → Refers W τ u → Refers W τ v → Refers W τ w →
      Testable W τ (fun x => good (u x) (δ x) (v x) (w x))
  transition : ∀ {X : Type} {τ : Input D X} {δ : X → Oracle D} {u v w : X → Obj D},
    Numerical W → Platform W τ δ → Refers W τ u → Refers W τ v → Refers W τ w →
      Testable W τ (fun x => move (δ x) (u x) (v x) (w x))

def Postable (F : Obj D → Obj D → Obj D → Prop) (Δ : Oracle D) (b s : Obj D) :=
  ∃ x, before x b ∧ Δ b (tag D 1) x ∧ F s b x

theorem postable_test (c : Controlled W F) (d : Numerical W) (e : Platform W τ δ)
    (l : Refers W τ u) (r : Refers W τ v) :
    Testable W τ (fun x => Postable F (δ x) (u x) (v x)) := by
  unfold Postable
  repeat' first | apply c d | calc_step

theorem tag_lt (d : m<n) : mem (tag D m) (tag D n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    apply (nat_succ _ _).mpr
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|h
    · exact .inr rfl
    exact .inl (ih h)

theorem in_window (d : m<n) (l : before x b) :
    Window g b (tag D n) b (tag D m) x ↔ Ask g b (tag D m) x :=
  and_iff_right ⟨.inr ⟨rfl,tag_lt d⟩,tag_mem _ _⟩ |>.trans (and_iff_right l)

theorem tag_eq : tag D m=tag D n ↔ m=n := (Terms.tag_injective D).eq_iff

namespace Play
variable (C : Play W)

def Pass (G : Obj D) (Δ : Oracle D) (b x : Obj D) :=
  Safe b (C.good G Δ b) (C.move Δ b) x

theorem pass_test (d : Numerical W) (e : Platform W τ δ)
    (l : Refers W τ u) (r : Refers W τ v) (s : Refers W τ w) :
    Testable W τ (fun x => C.Pass (u x) (δ x) (v x) (w x)) := by
  unfold Pass Safe Losing
  repeat' first | apply C.obligation d | apply C.transition d | calc_step

def line (E : Engine W) (G : Obj D) (Δ : Oracle D) (b i x : Obj D) :=
  (i=tag D 0 ∧ E.SlotZero Δ b x) ∨
  ((i=tag D 1 ∨ i=tag D 3) ∧ C.Pass G Δ b x) ∨
  (i=tag D 2 ∧ Postable E.request Δ b x)

theorem line_test (E : Engine W) (d : Numerical W) (e : Platform W τ δ)
    (l : Refers W τ u) (r : Refers W τ v) (s : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun x => C.line E (u x) (δ x) (v x) (w x) (u₁ x)) := by
  unfold line
  repeat' first | apply C.pass_test d | apply E.zero_test d | apply postable_test E.allowed d |
    calc_step

def recipe (E : Engine W) : Recipe W where
  run := C.line E
  check := fun d m v l s t => C.line_test E d (.part v l s) m l s t

theorem implements (E : Engine W) : Implements (C.recipe E) E := by
  intro G Δ b z
  simp [recipe,line,tag_eq]

theorem post (h : (C.recipe E).Records G z g) (v : mem b z ∨ b=z) (l : before x b) :
    Ask g b (tag D 2) x ↔ Postable E.request (Ask g) b x := by
  rw [h.read v _ (tag_mem _ _) _ l]
  simp only [Recipe.Body,recipe,line,tag_eq]
  simp
  unfold Postable
  exact exists_congr fun y => and_congr_right fun m =>
    and_congr (in_window (by decide : 1<2) m) Iff.rfl

def Accept (G g b : Obj D) (n : ℕ) (x : Obj D) :=
  C.Pass G (Window g b (tag D n)) b x

theorem qualify (h : (C.recipe E).Records G z g) (v : mem b z ∨ b=z) (l : before x b)
    (j : n=1 ∨ n=3) : Ask g b (tag D n) x ↔ C.Accept G g b n x := by
  rw [h.read v _ (tag_mem _ _) _ l]
  rcases j with rfl|rfl <;> simp [Recipe.Body,recipe,line,tag_eq,Accept]

theorem accept_test (n : ℕ) (d : Numerical W)
    (l : Refers W τ u) (r : Refers W τ v) (s : Refers W τ w) (k : Refers W τ u₁) :
    Testable W τ (fun x => C.Accept (u x) (v x) (w x) n (u₁ x)) :=
  C.pass_test d (.part r s (tag_test d n)) l s k
end Play
#print axioms Play.qualify
end GapStudy.ThreeSort.Local.Obj.BLBMS
