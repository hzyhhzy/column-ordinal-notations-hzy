import Bound.Skeleton
/-! Coding the two sorts of event and the open or closed reading
of a graph. The order on event codes is not used. -/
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



def frameEquiv : Frame ≃ Graph × ℕ × Bool where
  toFun p := (p.a,p.tip,p.shut)
  invFun z := ⟨z.1,z.2.1,z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def slotTag : Event → Bool
  | .slot _ => true
  | .start _ => false

def eventEquiv : Event ≃ Bool × ℕ where
  toFun e := (slotTag e,e.atV)
  invFun z := if z.1 then .slot z.2 else .start z.2
  left_inv e := by cases e <;> rfl
  right_inv z := by rcases z with ⟨_|_,n⟩ <;> rfl

instance frameCode : Primcodable Frame := Primcodable.ofEquiv _ frameEquiv
instance eventCode : Primcodable Event := Primcodable.ofEquiv _ eventEquiv

theorem pr_frame : Primrec frameEquiv := Primrec.of_equiv
theorem pr_unframe : Primrec frameEquiv.symm := Primrec.of_equiv_symm
theorem pr_event : Primrec eventEquiv := Primrec.of_equiv
theorem pr_unevent : Primrec eventEquiv.symm := Primrec.of_equiv_symm

theorem Rule.BLBMS.Frame.mk {a : X → Graph} {b : X → ℕ} {c : X → Bool}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => Frame.mk (a x) (b x) (c x)) :=
  pr_unframe.comp (ha.pair (hb.pair hc))

theorem Rule.BLBMS.Frame.a {a : X → Frame}
    (ha : Primrec a) :
    Primrec (fun x => Frame.a (a x)) :=
  Primrec.fst.comp (pr_frame.comp ha)

theorem Rule.BLBMS.Frame.tip {a : X → Frame}
    (ha : Primrec a) :
    Primrec (fun x => Frame.tip (a x)) :=
  Primrec.fst.comp (Primrec.snd.comp (pr_frame.comp ha))

theorem Rule.BLBMS.Frame.shut {a : X → Frame}
    (ha : Primrec a) :
    Primrec (fun x => Frame.shut (a x)) :=
  Primrec.snd.comp (Primrec.snd.comp (pr_frame.comp ha))

theorem Rule.BLBMS.Event.start {a : X → ℕ}
    (ha : Primrec a) :
    Primrec (fun x => Event.start (a x)) :=
  pr_unevent.comp ((Primrec.const false).pair ha)

theorem Rule.BLBMS.Event.slot {a : X → ℕ}
    (ha : Primrec a) :
    Primrec (fun x => Event.slot (a x)) :=
  pr_unevent.comp ((Primrec.const true).pair ha)

theorem Rule.BLBMS.Event.atV {a : X → Event}
    (ha : Primrec a) :
    Primrec (fun x => Event.atV (a x)) :=
  Primrec.snd.comp (pr_event.comp ha)

theorem Rule.BLBMS.Logic.slotTag {a : X → Event}
    (ha : Primrec a) :
    Primrec (fun x => slotTag (a x)) :=
  Primrec.fst.comp (pr_event.comp ha)

theorem Rule.BLBMS.Cell.mk {a : X → ℕ} {b : X → ℕ} {c : X → Bool} {d : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) (hd : Primrec d) :
    Primrec (fun x => Cell.mk (a x) (b x) (c x) (d x)) :=
  PR.mk ha hb hc hd


theorem pr_cases {e : X → Event} {f : X → Event → Y} (h : Primrec e)
    (l : Primrec fun x => f x (.start (e x).atV))
    (r : Primrec fun x => f x (.slot (e x).atV)) :
    Primrec fun x => f x (e x) :=
  (Primrec.cond (Rule.BLBMS.Logic.slotTag h) r l).of_eq fun x => by cases e x <;> rfl

theorem present_cases {e : X → Event} {R : X → Event → Prop} (h : Primrec e)
    (l : Present fun x => R x (.start (e x).atV))
    (r : Present fun x => R x (.slot (e x).atV)) :
    Present fun x => R x (e x) := by
  have p := Present.equal (Rule.BLBMS.Logic.slotTag h) (Primrec.const true)
  exact ((p.both r).either (p.neg.both l)).iff fun x => by
    cases e x <;> simp [slotTag,Event.atV]

theorem Rule.BLBMS.Event.base {a : X → Graph} {b : X → Event}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Event.base (a x) (b x)) := by
  apply pr_cases (f:=fun x => _root_.BLBMS.Event.base (a x)) hb <;> simp only [_root_.BLBMS.Event.base] <;> express

theorem Rule.BLBMS.Frame.closing {a : X → Graph} {b : X → Event}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Frame.closing (a x) (b x)) := by
  apply pr_cases (f:=fun x => _root_.BLBMS.Frame.closing (a x)) hb <;> simp only [_root_.BLBMS.Frame.closing] <;> express


theorem Rule.BLBMS.Frame.Edge {a : X → Frame} {b : X → Event}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Frame.Edge (a x) (b x)) := by
  apply pr_cases (f:=fun x => _root_.BLBMS.Frame.Edge (a x)) hb
  · simp only [_root_.BLBMS.Frame.Edge]; express
  simp only [_root_.BLBMS.Frame.Edge]
  refine Primrec.ite (Primrec.eq.comp ?_ ?_) ?_
    (Primrec.ite ((Primrec.nat_lt.comp ?_ ?_).and (Primrec.nat_lt.comp ?_ ?_)) ?_ ?_)
  all_goals express

theorem Rule.BLBMS.unstar {a : X → Graph} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => unstar (a x) (b x)) := by
  unfold _root_.BLBMS.unstar
  refine Primrec.list_set.comp ha (hb.pair ?_)
  express

theorem Rule.BLBMS.Frame.trim {a : X → Frame} {b : X → Event}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Frame.trim (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.trim
  express

theorem Rule.BLBMS.Frame.block {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Frame.block (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.block
  express

theorem Rule.BLBMS.Frame.bareAt {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Frame.bareAt (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.bareAt
  express

theorem Rule.BLBMS.Frame.dropStar {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Frame.dropStar (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.dropStar
  express

theorem Rule.BLBMS.Frame.beforeAt {a : X → Frame} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Frame.beforeAt (a x) (b x)) := by
  unfold _root_.BLBMS.Frame.beforeAt
  express


#print axioms Rule.BLBMS.Frame.trim

end
end BLBMS.Logic
