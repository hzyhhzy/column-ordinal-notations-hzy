import Bound.FiniteMap
/-! A single natural code will carry a choice of the two
retained sets and a map, together with the cut parameters. -/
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

structure Ticket where
  i : ℕ
  r : ℕ
  l : ℕ
  t : ℕ
  m : ℕ
  c : Bool
  left : List ℕ
  right : List ℕ
  data : List ℕ
  deriving Inhabited

def ticketEquiv : Ticket ≃ ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ × List ℕ × List ℕ where
  toFun d := (d.i,d.r,d.l,d.t,d.m,d.c,d.left,d.right,d.data)
  invFun z := ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1,z.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.1,z.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance ticketCode : Primcodable Ticket := Primcodable.ofEquiv _ ticketEquiv

theorem pr_ticket : Primrec ticketEquiv := Primrec.of_equiv

theorem Rule.BLBMS.Logic.Ticket.i {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).i) :=
  Primrec.fst.comp (pr_ticket.comp h)

theorem Rule.BLBMS.Logic.Ticket.r {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).r) :=
  Primrec.fst.comp (Primrec.snd.comp (pr_ticket.comp h))

theorem Rule.BLBMS.Logic.Ticket.l {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).l) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (pr_ticket.comp h)))

theorem Rule.BLBMS.Logic.Ticket.t {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).t) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (pr_ticket.comp h))))

theorem Rule.BLBMS.Logic.Ticket.m {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).m) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (pr_ticket.comp h)))))

theorem Rule.BLBMS.Logic.Ticket.c {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).c) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (pr_ticket.comp h))))))

theorem Rule.BLBMS.Logic.Ticket.left {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).left) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (pr_ticket.comp h)))))))

theorem Rule.BLBMS.Logic.Ticket.right {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).right) :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (pr_ticket.comp h))))))))

theorem Rule.BLBMS.Logic.Ticket.data {a : X → Ticket} (h : Primrec a) :
    Primrec (fun x => (a x).data) :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (pr_ticket.comp h))))))))

namespace Ticket

def src (d : Ticket) (p : Frame) := keys d.left p.a.length
def dst (d : Ticket) (q : Frame) := keys d.right q.a.length
def send (d : Ticket) := lookup d.data
def push (d : Ticket) := Event.push d.send
def kept (d : Ticket) (p : Frame) := Stayed d.r d.l p.a (d.src p)
def old (d : Ticket) (p : Frame) := TailEvent d.r (d.src p)
def new (d : Ticket) (q : Frame) := TailEvent d.t (d.dst q)
def fit (d : Ticket) (p s q : Frame) :=
  Weld p s q d.i d.r d.l d.t d.m (d.src p) (d.dst q) d.send d.c

variable {p q p' q' s : Frame} {e u : Event} {x i r l t m : ℕ} {c : Bool}
    {K L : ℕ → Prop} {F G : ℕ → ℕ}

def pack (_A : Weld p s q i r l t m K L F c) : Ticket :=
  ⟨i,r,l,t,m,c,selectKeys p.a.length K,selectKeys q.a.length L,tabulate p.a.length F⟩

theorem packed (A : Weld p s q i r l t m K L F c) : (pack A).fit p s q := by
  unfold fit src dst send
  simp only [pack,select_eq A.src.bound,select_eq A.dst.bound]
  exact change_map A fun _ h => table_eq h

theorem pack_send (A : Weld p s q i r l t m K L F c) (h : x < p.a.length) :
    (pack A).send x = F x := table_eq h

variable {d : Ticket}

theorem chunk (A : d.fit p s q) (v : d.old p e) (h : p.Live e) :
    d.fit (p.trim e) s (q.trim (d.push e)) := by
  unfold fit at A ⊢
  have B := A.chunk v h
  have l := (h.restrict A.start).same.left
  have k := ((A.forward v h).2.restrict A.finish).same.left
  unfold src dst at B
  rw [keys_down l, keys_down k] at B
  exact B

theorem expand (A : d.fit p s q) (h : p'.Hide p x) :
    ∃ q', q'.Hide q (d.send x) ∧ d.fit p' s q' := by
  unfold fit at A ⊢
  obtain ⟨q',v,b⟩ := A.expand h
  refine ⟨_,v,?_⟩
  unfold src dst
  rw [←h.eq,←v.eq]
  exact b

end Ticket

theorem Rule.BLBMS.Logic.keys {a : X → List ℕ} {b : X → ℕ} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => keys (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Logic.keys
  express

theorem Rule.BLBMS.Logic.Ticket.src {a : X → Ticket} {b : X → Frame} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Ticket.src (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Logic.Ticket.src
  express

theorem Rule.BLBMS.Logic.Ticket.dst {a : X → Ticket} {b : X → Frame} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Ticket.dst (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Logic.Ticket.dst
  express

theorem Rule.BLBMS.Logic.Ticket.kept {a : X → Ticket} {b : X → Frame} {c : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Ticket.kept (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Logic.Ticket.kept Stayed
  express

theorem Rule.BLBMS.Logic.Ticket.old {a : X → Ticket} {b : X → Frame} {c : X → Event}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Ticket.old (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Logic.Ticket.old TailEvent
  express

theorem Rule.BLBMS.Logic.Ticket.new {a : X → Ticket} {b : X → Frame} {c : X → Event}
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Present (fun x => Ticket.new (a x) (b x) (c x)) := by
  unfold _root_.BLBMS.Logic.Ticket.new TailEvent
  express


theorem Rule.BLBMS.Logic.Ticket.send {a : X → Ticket} {b : X → ℕ}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Ticket.send (a x) (b x)) := by
  unfold _root_.BLBMS.Logic.Ticket.send
  express

theorem Rule.BLBMS.Logic.Ticket.push {a : X → Ticket} {b : X → Event}
    (ha : Primrec a) (hb : Primrec b) :
    Primrec (fun x => Ticket.push (a x) (b x)) := by
  apply pr_cases (f:=fun x => _root_.BLBMS.Logic.Ticket.push (a x)) hb <;>
    simp only [_root_.BLBMS.Logic.Ticket.push,Event.push] <;> express


#print axioms Ticket.packed
#print axioms Ticket.chunk
#print axioms Ticket.expand

end
end BLBMS.Logic
