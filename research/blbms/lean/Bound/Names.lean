import Bound.Play
/-! A term of numerical sort stands for an internally coded natural.
The extra sort is eliminated using quantifiers bounded by omega. -/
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

def RMap (W : Scope D) (υ : Input D Y) (τ : Input D X) (π : Y → X) :=
  ∀ ⦃u⦄, Refers W τ u → Refers W υ (fun y => u (π y))

theorem proj_map (W : Scope D) (τ : Input D X) : RMap W (extra τ) τ Prod.fst :=
  fun _ v => v.fst

theorem refl_map (W : Scope D) (τ : Input D X) : RMap W τ τ id := fun _ v => v

def NRead (W : Scope D) (τ : Input D X) (ξ : X → M.N) :=
  ∀ ⦃Y : Type⦄ ⦃υ : Input D Y⦄ ⦃π : Y → X⦄, RMap W υ τ π →
    ∀ ⦃σ⦄, Refers W υ σ → Testable W υ (fun y => σ y=natObj D (ξ (π y)))

noncomputable def getNat (x : Obj D) : M.N := by
  classical
  exact if v : Here x then ((numbers _).mp v).choose else D.B.zero

theorem getNat_spec (h : Here x) : x=natObj D (getNat x) := by
  rw [getNat,dif_pos h]
  exact ((numbers _).mp h).choose_spec.symm

@[simp] theorem getNat_nat (D : Basis M) [OrderedBasis D] (i : M.N) :
    getNat (natObj D i) = i :=
  nat_inj _ (getNat_spec (nat_mem D i)).symm

theorem getNat_iff : y=natObj D (getNat x) ↔
    (Here x ∧ y=x) ∨ (¬Here x ∧ y=tag D 0) := by
  by_cases l : Here x
  · simp only [l,← getNat_spec l,true_and,not_true,false_and,or_false]
  simp only [getNat,l,false_and,not_false_eq_true,true_and,false_or]
  rfl

namespace NRead

theorem pull (m : NRead W τ ξ) (e : RMap W υ τ π) : NRead W υ (fun y => ξ (π y)) :=
  fun {_ _ ρ} t _ a => m (π:=π ∘ ρ) (fun _ h => t (e h)) a

theorem fst (m : NRead W τ ξ) : NRead W (extra τ) (fun y => ξ y.1) :=
  m.pull (proj_map _ _)

theorem unbind {s : X × Obj D → M.N}
    (e : ∀ x, s (x.1,omegaObj D) = s x)
    (p : NRead W τ (fun x => s (x,omegaObj D))) : NRead W (extra τ) s :=
  (show (fun x : X × Obj D => s (x.1,omegaObj D)) = s from funext e) ▸ p.fst

theorem const (d : Numerical W) (i : M.N) : NRead W τ (fun _ => i) :=
  fun {_ _ _} _ _ s => s.eq (.nat d i)

theorem number (d : Numerical W) (a : Refers W τ u) :
    NRead W τ (fun x => getNat (u x)) := by
  intro Y υ ρ e σ f
  have q := (e a).here d
  exact ((q.and (f.eq (e a))).or (q.neg.and (f.eq (tag_test d 0)))).congr
    fun _ => getNat_iff.symm

theorem is (m : NRead W τ ξ) (a : Refers W τ u) :
    Testable W τ (fun x => u x=natObj D (ξ x)) :=
  m (refl_map _ _) a

theorem bind (d : Numerical W) (m : NRead W τ ξ)
    (p : Testable W (extra τ) (fun x => R x.1 x.2)) :
    Testable W τ (fun x => R x (natObj D (ξ x))) := by
  have b := (m (proj_map W τ) (Refers.snd W τ)).and p
  exact (Testable.exMem (R:=fun x z => z=natObj D (ξ x) ∧ R x z)
    (Refers.omega d) b).congr fun x => by simp [nat_mem]

end NRead

theorem Testable.exN (d : Numerical W)
    (p : Testable W (extra τ) (fun x => P₀ x.1 (getNat x.2))) :
    Testable W τ (fun x => ∃ i, P₀ x i) := by
  apply (Testable.exMem (R:=fun x y => P₀ x (getNat y)) (Refers.omega d) p).congr
  intro x
  constructor
  · rintro ⟨_,_,h⟩; exact ⟨_,h⟩
  rintro ⟨i,h⟩; exact ⟨_,nat_mem D i,by simpa using h⟩

theorem Testable.allN (d : Numerical W)
    (p : Testable W (extra τ) (fun x => P₀ x.1 (getNat x.2))) :
    Testable W τ (fun x => ∀ i, P₀ x i) :=
  (Testable.exN (P₀:=fun x i => ¬ P₀ x i) d p.neg).neg.congr fun _ => by simp

end GapStudy.ThreeSort.Local.Obj.BLBMS
