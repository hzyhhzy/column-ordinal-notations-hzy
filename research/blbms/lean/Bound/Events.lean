import Bound.FrameCode
/-! Event predicates, change of reading, and predecessor. -/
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


theorem inside_iff {a : Graph} {e u : Event} :
    Event.inside a e u ↔ slotTag u = true ∧
      (slotTag e = true → slotLt (site a e.atV) e.atV u.atV) := by
  cases e <;> cases u <;> simp [Event.inside,slotTag,Event.atV]

theorem Rule.BLBMS.Event.inside {a : X → Graph} {b : X → Event} {c : X → Event}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Event.inside (a x) (b x) (c x)) := by
  simp only [inside_iff]
  express

theorem Rule.BLBMS.Event.lt {a : X → Graph} {b : X → Event} {c : X → Event}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Event.lt (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Event.lt
  express

mk_iff_of_inductive_prop BLBMS.Frame.Ok Frame_Ok_fields
theorem Rule.BLBMS.Frame.Ok {a : X → Frame}
    (ha : Primrec a) :
    Present (fun x => Frame.Ok (a x)) := by
  simp only [Frame_Ok_fields]
  express

theorem Rule.BLBMS.Frame.On {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.On (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.On
  express

theorem Rule.BLBMS.Frame.Closed {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.Closed (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.Closed
  express

theorem Rule.BLBMS.Frame.Enter {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.Enter (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.Enter
  express

theorem Rule.BLBMS.Frame.Live {a : X → Frame} {b : X → Event}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.Live (a x) (b x)) := by
  apply present_cases (R:=fun x => _root_.BLBMS.Frame.Live (a x)) hb <;>
    simp only [_root_.BLBMS.Frame.Live] <;> express

theorem Rule.BLBMS.Frame.Last {a : X → Frame} {b : X → Event}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.Last (a x) (b x)) := by
  apply present_cases (R:=fun x => _root_.BLBMS.Frame.Last (a x)) hb <;>
    simp only [_root_.BLBMS.Frame.Last] <;> express

theorem Rule.BLBMS.Frame.Hide {a : X → Frame} {b : X → Frame} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Frame.Hide (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Frame.Hide
  express

theorem Rule.BLBMS.Frame.Bare {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.Bare (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.Bare
  express

theorem Rule.BLBMS.Frame.Star {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.Star (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.Star
  express

theorem Rule.BLBMS.Frame.Blank {a : X → Frame}
    (ha : Primrec a) :
    Present (fun x => Frame.Blank (a x)) := by
  unfold _root_.BLBMS.Frame.Blank
  express

theorem Rule.BLBMS.Frame.ReadyEnd {a : X → Frame}
    (ha : Primrec a) :
    Present (fun x => Frame.ReadyEnd (a x)) := by
  unfold _root_.BLBMS.Frame.ReadyEnd
  express

mk_iff_of_inductive_prop BLBMS.Frame.Subread Frame_Subread_fields
theorem Rule.BLBMS.Frame.Subread {a : X → Frame} {b : X → Frame}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.Subread (a x) (b x)) := by
  simp only [Frame_Subread_fields]
  express

mk_iff_of_inductive_prop BLBMS.Frame.Previous Frame_Previous_fields
theorem Rule.BLBMS.Frame.Previous {a : X → Frame} {b : X → Frame} {c : X → Event}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Frame.Previous (a x) (b x) (c x)) := by
  simp only [Frame_Previous_fields]
  express

mk_iff_of_inductive_prop BLBMS.Frame.AtHead Frame_AtHead_fields
theorem Rule.BLBMS.Frame.AtHead {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Present (fun x => Frame.AtHead (a x) (b x)) := by
  simp only [Frame_AtHead_fields]
  express


#print axioms Rule.BLBMS.Frame.Previous

end
end BLBMS.Logic
