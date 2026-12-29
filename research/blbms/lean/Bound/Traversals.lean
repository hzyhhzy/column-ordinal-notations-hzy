import Bound.Geometry
import Bound.Walks
/-! Two uses of the table lemma. Neither the path length nor
the number of iterations of the closure has to be a standard
number in the eventual model. -/
namespace BLBMS.Logic
open GapStudy.ThreeSort.Local.Arith
open Encodable
open scoped Classical
noncomputable section
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {P Q : X → Prop} {U : X → Y → Prop} {f g : X → Y} {Γ : Context}

set_option maxHeartbeats 1000000

set_option linter.dupNamespace false
set_option autoImplicit false


theorem ray_iff {a : Graph} {i r y : ℕ} {b : Bool} :
    Ray a i r y b ↔
      Walk (fun z : ℕ × Bool => z.1 = y ∧ z.2 = true ∧ Slot a r y)
        (fun z w => IsHead a w.1 ∧ z.1 = dest a w.1 ∧ w.2 = ((cell a w.1).star && z.2))
        (i,b) := by
  constructor
  · intro h
    induction h with
    | stop g => exact .begin ⟨rfl,rfl,g⟩
    | hop e _ ih => exact .more ih ⟨e,rfl,rfl⟩
  intro h
  suffices ∀ z : ℕ × Bool,
      Walk (fun z : ℕ × Bool => z.1 = y ∧ z.2 = true ∧ Slot a r y)
        (fun z w => IsHead a w.1 ∧ z.1 = dest a w.1 ∧ w.2 = ((cell a w.1).star && z.2)) z →
      Ray a z.1 r y z.2 from this (i,b) h
  intro z w
  induction w with
  | begin m => rw [m.1,m.2.1]; exact .stop m.2.2
  | more _ q ih => rw [q.2.1] at ih; rw [q.2.2]; exact .hop q.1 ih

theorem Rule.BLBMS.Ray {a : X → Graph} {b : X → ℕ} {c : X → ℕ} {d : X → ℕ} {e : X → Bool}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) (he : Primrec e) :
    Present (fun x => Ray (a x) (b x) (c x) (d x) (e x)) := by
  simp only [ray_iff,walk_iff,Certified]
  express

theorem Rule.BLBMS.Seam {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Seam (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Seam
  express

mk_iff_of_inductive_prop BLBMS.Coherent Coherent_fields
theorem Rule.BLBMS.Coherent {a : X → Graph}
    (ha : Primrec a) :
    Present (fun x => Coherent (a x)) := by
  simp only [Coherent_fields]
  express

theorem Rule.BLBMS.BoundLeft {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => BoundLeft (a x) (b x)) := by
  unfold _root_.BLBMS.BoundLeft
  express

theorem Rule.BLBMS.Required {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Required (a x) (b x)) := by
  unfold _root_.BLBMS.Required
  express

theorem Rule.BLBMS.Anchor {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Anchor (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Anchor
  express


theorem core_iff {a : Graph} {h i : ℕ} :
    Core a h i ↔ Walk (Anchor a h) (fun x y => IsHead a x ∧ h < dest a x ∧ y = dest a x) i := by
  constructor
  · intro g
    induction g with
    | base e => exact .begin e
    | next _ p q ih => exact .more ih ⟨p,q,rfl⟩
  intro g
  induction g with
  | begin m => exact .base m
  | more _ q ih => rw [q.2.2]; exact .next ih q.1 q.2.1

theorem Rule.BLBMS.Core {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Core (a x) (b x) (c x)) := by
  simp only [core_iff,walk_iff,Certified]
  express

theorem Rule.BLBMS.Wrap {a : X → Graph} {b : X → ℕ} {c : X → ℕ} {d : X → ℕ} {e : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) (he : Primrec e) :
    Present (fun x => Wrap (a x) (b x) (c x) (d x) (e x)) := by
  unfold _root_.BLBMS.Wrap
  express


#print axioms Rule.BLBMS.Ray
#print axioms Rule.BLBMS.Core

end
end BLBMS.Logic
