import Bound.Ticket
/-! A first-order check on a match certificate. -/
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


theorem Rule.BLBMS.MeetsRoot {a : X → Graph} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => MeetsRoot (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.MeetsRoot
  express

theorem Rule.BLBMS.SpecialCut {a : X → Bool} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => SpecialCut (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.SpecialCut
  express

theorem Rule.BLBMS.Pivot {a : X → Graph} {b : X → ℕ} {c : X → ℕ} {d : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Present (fun x => Pivot (a x) (b x) (c x) (d x)) := by
  unfold _root_.BLBMS.Pivot
  express


theorem Rule.BLBMS.fed {a : X → ℕ} {b : X → Bool} (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => fed (a x) (b x)) :=
  Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.nat_add.comp ha (Primrec.const 1)) ha

mk_iff_of_inductive_prop BLBMS.Feed Feed_fields
theorem Rule.BLBMS.Feed {a : X → Frame} {b : X → Frame} {c : X → ℕ} {d : X → ℕ} {e : X → Bool}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) (he : Primrec e) :
    Present (fun x => Feed (a x) (b x) (c x) (d x) (e x)) := by
  simp only [Feed_fields]
  express


mk_iff_of_inductive_prop BLBMS.Band Band_fields
mk_iff_of_inductive_prop BLBMS.BandMap BandMap_fields
mk_iff_of_inductive_prop BLBMS.Bridge Bridge_fields
mk_iff_of_inductive_prop BLBMS.Stitch Stitch_fields
mk_iff_of_inductive_prop BLBMS.Thread Thread_fields
mk_iff_of_inductive_prop BLBMS.Weld Weld_fields

theorem Rule.BLBMS.Logic.Ticket.fit {a : X → Ticket} {b : X → Frame} {c : X → Frame} {d : X → Frame}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Present (fun x => Ticket.fit (a x) (b x) (c x) (d x)) := by
  simp only [_root_.BLBMS.Logic.Ticket.fit,Weld_fields,Thread_fields,Stitch_fields,
    Bridge_fields,BandMap_fields,Band_fields,Screen,Stayed]
  express


#print axioms Rule.BLBMS.Logic.Ticket.fit

end
end BLBMS.Logic
