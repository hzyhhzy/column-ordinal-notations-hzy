import BLBMS.Unstar
/-! The three readings used by the star criterion. The original
height and the bare version have exactly the same open predecessor. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}

theorem Window.lastBlock (p : Window a b b.length) (g : past a x=a.length) :
    past b x=b.length := by
  apply Nat.le_antisymm (past_le _ _)
  apply Nat.le_of_not_lt
  intro l
  have := p.symm.past_eq l
  have := p.left
  omega

theorem ClearAt.safe (v : ClearAt a x) : Safe a x :=
  fun _ l m => Nat.le_of_not_lt (fun k => v _ ⟨l,k⟩ m)

namespace Frame
def dropStar (p : Frame) (x : Nat) : Frame := ⟨unstar p.a x,p.tip,false⟩
def bareAt (p : Frame) (x : Nat) : Frame := ⟨(unstar p.a x).take (x+1),p.tip,false⟩
def beforeAt (p : Frame) (x : Nat) : Frame := ⟨p.a.take x,p.tip,false⟩

structure AtHead (p : Frame) (x : Nat) : Prop where
  ok : p.Ok
  head : IsHead p.a x
  last : p.Last (.slot x)

namespace AtHead
variable (d : AtHead p x)
include d

theorem endData :
    x ∈ heads p.a p.tip ∧ p.shut=false ∧ past p.a x=p.a.length :=
  d.last.heads d.ok d.head

theorem lt : p.tip < x := (head_mem d.endData.1).1
theorem clear : ClearAt p.a x := (d.last.live d.ok).clear d.ok
theorem prefix_len : (p.beforeAt x).a.length = x :=
  List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt d.head.bound))

theorem drop : AtHead (p.dropStar x) x ∧ ¬marked (p.dropStar x).a x ∧
    canon (p.dropStar x).a=canon p.a := by
  have c := unstar_clip d.endData.2.2
  have l : p.tip < (unstar p.a x).length := by simpa using d.ok.column.bound
  have k : x < (unstar p.a x).length := by simpa using d.head.bound
  have v : ClearAt (unstar p.a x) p.tip := by
    intro z h m
    exact d.ok.clear _ ((c.within l).mpr h) (c.weak (Nat.lt_trans h.1 l) m)
  refine ⟨⟨⟨d.ok.valid.unstar d.endData.2.2 d.clear,c.col l d.ok.column,
    c.lastBlock d.ok.final,v⟩,c.head k d.head,.inr ⟨(c.mem k).mp d.endData.1,
      rfl,c.lastBlock d.endData.2.2⟩⟩,?_,?_⟩
  · change ¬marked (unstar p.a x) x
    simp [marked,unstar_cell _ _ d.head.bound]
  change canon (unstar p.a x)=_
  rw [c.canon,unstar_length,cut,List.take_length]

theorem cap (m : ¬marked p.a x) :
    let q : Frame := ⟨p.a.take (x+1),p.tip,false⟩
    q.Ok ∧ q.Bare x := by
  have l : (p.a.take (x+1)).length=x+1 :=
    List.length_take.trans (Nat.min_eq_left d.head.bound)
  have C := Same.cut p.a (x+1)
  have v : x < (p.a.take (x+1)).length := by omega
  have u := Nat.lt_trans d.lt v
  have t : x+1 ≤ past p.a p.tip := by rw [d.ok.final]; exact d.head.bound
  exact ⟨⟨⟨d.ok.valid.1.take (d.clear.after m) d.head.bound,
    C.clip.finished d.ok.valid.2⟩,C.key.col u d.ok.column,past_take _ _ _ t,C.clear u d.ok.clear⟩,
    .inr ⟨(C.key.mem v).mp d.endData.1,rfl,past_take _ _ _ (past_gt d.head.bound)⟩,
    C.key.head v d.head,fun h => m ((C.mark v).mpr h),l⟩

theorem bare : (p.bareAt x).Ok ∧ (p.bareAt x).Bare x := d.drop.1.cap d.drop.2.1

theorem same : Same p.a (p.bareAt x).a x := by
  have k : x+1 ≤ (unstar p.a x).length := by rw [unstar_length]; exact d.head.bound
  exact (unstar_same d.head.bound).trans ((prefix_same k).symm.down (Nat.le_succ _))

theorem previous : Subread p (p.beforeAt x) := by
  have w := Same.cut p.a x
  have h : p.tip < (p.a.take x).length := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt d.head.bound)]; exact d.lt
  exact ⟨d.ok,⟨⟨d.ok.valid.1.take d.clear.safe (Nat.le_of_lt d.head.bound),
      w.clip.finished d.ok.valid.2⟩,w.key.col h d.ok.column,
    past_take _ _ p.tip (by rw [d.ok.final]; exact Nat.le_of_lt d.head.bound),
    w.clear h d.ok.clear⟩,w,.inr rfl,by intro m; contradiction⟩

theorem beforeBare : (p.bareAt x).beforeAt x=p.beforeAt x :=
  congrArg (fun a => Frame.mk a p.tip false) d.same.take.symm

end AtHead

theorem Star.drop (h : p.Star x) (s : Ok p) :
    AtHead (p.dropStar x) x ∧ ¬marked (p.dropStar x).a x ∧ canon (p.dropStar x).a=canon p.a :=
  AtHead.drop ⟨s,h.2.1,h.1⟩

#print axioms Star.drop
end Frame
end BLBMS
