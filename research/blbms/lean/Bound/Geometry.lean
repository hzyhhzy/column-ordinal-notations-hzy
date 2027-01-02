import Bound.Primitives
/-! Arithmetical definitions of the local shape conditions. -/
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


mk_iff_of_inductive_prop BLBMS.IsCol IsCol_fields
theorem Rule.BLBMS.IsCol {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => IsCol (a x) (b x)) := by
  simp only [IsCol_fields]
  express

mk_iff_of_inductive_prop BLBMS.IsHead IsHead_fields
theorem Rule.BLBMS.IsHead {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => IsHead (a x) (b x)) := by
  simp only [IsHead_fields]
  express

theorem Rule.BLBMS.Within {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Within (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Within
  express

theorem Rule.BLBMS.slotLt {a : X → ℕ} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => slotLt (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.slotLt
  express

theorem Rule.BLBMS.marked {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => marked (a x) (b x)) := by
  unfold _root_.BLBMS.marked
  express

mk_iff_of_inductive_prop BLBMS.Slot Slot_fields
theorem Rule.BLBMS.Slot {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Slot (a x) (b x) (c x)) := by
  simp only [Slot_fields]
  express

mk_iff_of_inductive_prop BLBMS.Link Link_fields
theorem Rule.BLBMS.Link {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Link (a x) (b x)) := by
  simp only [Link_fields]
  express

mk_iff_of_inductive_prop BLBMS.Form Form_fields
theorem Rule.BLBMS.Form {a : X → Graph}
    (ha : Primrec a) :
    Present (fun x => Form (a x)) := by
  simp only [Form_fields]
  express

mk_iff_of_inductive_prop BLBMS.Same Same_fields
theorem Rule.BLBMS.Same {a : X → Graph} {b : X → Graph} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Same (a x) (b x) (c x)) := by
  simp only [Same_fields]
  express

mk_iff_of_inductive_prop BLBMS.Opening Opening_fields
theorem Rule.BLBMS.Opening {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Opening (a x) (b x) (c x)) := by
  simp only [Opening_fields]
  express

theorem Rule.BLBMS.Port {a : X → Graph} {b : X → ℕ} {c : X → ℕ} {d : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Present (fun x => Port (a x) (b x) (c x) (d x)) := by
  unfold _root_.BLBMS.Port
  express

theorem Rule.BLBMS.ClearAt {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => ClearAt (a x) (b x)) := by
  unfold _root_.BLBMS.ClearAt
  express

theorem Rule.BLBMS.NextHead {a : X → Graph} {b : X → ℕ} {c : X → ℕ} {d : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Present (fun x => NextHead (a x) (b x) (c x) (d x)) := by
  unfold _root_.BLBMS.NextHead
  express

theorem Rule.BLBMS.Face {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Face (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Face
  express

theorem Rule.BLBMS.Later {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Later (a x) (b x)) := by
  unfold _root_.BLBMS.Later
  express


theorem Rule.BLBMS.site {a : X → Graph} {b : X → ℕ} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => site (a x) (b x)) :=
  Primrec.ite (Primrec.eq.comp (PR.column.comp (PR.atCell.comp ha hb)) (Primrec.const true))
    hb (PR.owner_pr.comp ha hb)

#print axioms Rule.BLBMS.Form

end
end BLBMS.Logic
