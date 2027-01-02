import BLBMS.Previous
/-! Removing a closing event. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

namespace Frame

def reopen (p : Frame) : Frame := ⟨p.a,p.tip,false⟩

theorem Ok.reopen (s : p.Ok) : p.reopen.Ok := ⟨s.valid,s.column,s.final,s.clear⟩

theorem On.no_head_past (_m : p.On r) (_s : Ok p) (h : x ∈ heads p.a r)
    (b : p.Closed r) : ¬p.Enter x := by
  intro k
  rcases b with b|⟨rfl,_⟩
  · exact Nat.not_lt_of_ge (Nat.le_trans (head_within h).nested b) k.2
  exact Nat.not_lt_of_ge (Nat.le_of_lt (head_mem h).1) k.1

theorem Ok.closed (s : Ok p) (h : p.shut=true) : Previous p p.reopen (.slot p.tip) := by
  have v : Subread p p.reopen :=
    ⟨s,s.reopen,⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩,.inr rfl,by intro k; contradiction⟩
  refine ⟨v,.inl ⟨rfl,h⟩,?_,?_,?_⟩
  · intro m
    exact (m.2.1 s.column.kind).elim (fun a => Nat.not_le_of_lt (past_gt s.column.bound) a)
      fun a => Bool.noConfusion a.2
  · intro f l t
    exact v.at_same rfl l (l.bound s) fun _ e u => t.ne (e.trans (congrArg _ u))
  intro i m
  have k : p.Edge i=p.a.length := by
    cases i with
    | start => exact m.start.2.2
    | slot x =>
      rcases m with ⟨_,n⟩|⟨g,_,w⟩
      · contradiction
      rw [edge_head (p:=p) (s.column.head g)
        (On.no_head_past (.inr rfl) s g (.inr ⟨rfl,h⟩))]
      exact w
  have t : i.base p.a=p.tip := m.base s.reopen
  have o : closing p.a i=false := m.shut s.reopen
  rw [trim,t,k,o,List.take_length]; rfl

theorem Blank.last (m : p.Blank) : p.Last (.start p.tip) := m
theorem Blank.size (m : p.Blank) : p.a.length=p.tip+1 := m.2.2.symm

theorem Blank.live_iff (m : p.Blank) (s : p.Ok) (k : p.Live e) :
    e=.start p.tip ∨ e.base p.a < p.tip := by
  rcases m.last.cases s k with l|l|⟨_,q⟩
  · exact .inl l
  · exact .inr l
  cases e <;> contradiction

theorem ColStart (s : Ok p) (m : p.On r) : (p.trim (.start r)).Blank :=
  Live.terminal (e:=.start r) m s

theorem EarlierEnd (s : Ok p) (m : p.On r) (_k : p.Closed r) :
    (p.trim (.slot r)).shut=true :=
  (m.col s).kind
end Frame
end BLBMS
