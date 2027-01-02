import BLBMS.Auxiliary
/-! A full physical match with an explicit supply and cut event. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


variable {p q p' q' w : Frame} {e f g : Event}

variable {s : Frame}

def Pivot (a : Graph) (r l i : Nat) :=
  (i=r ∧ l=past a r) ∨ (i=l ∧ i ∈ heads a r)

def fed (m : Nat) (c : Bool) := if c then m+1 else m

structure Feed (s q : Frame) (t m : Nat) (c : Bool) : Prop where
  valid : s.Ok
  same : Same s.a q.a s.a.length
  apex : s.tip=t
  openEnd : s.shut=false
  length : s.a.length=fed m c

structure Weld (p s q : Frame) (i r l t m : Nat)
    (K L : Nat → Prop) (F : Nat → Nat) (c : Bool) : Prop extends Thread p q r l t m K L F c where
  pivot : Pivot p.a r l i
  feed : Feed s q t m c

theorem Pivot.slot (g : IsCol a r) (h : Pivot a r l i) : Slot a r i :=
  ⟨g,h.imp And.left And.right⟩

theorem Pivot.restrict (h : Pivot a r l i) (p : Same a b b.length)
    (k : l≤b.length) (z : l<past a r → l<b.length) : Pivot b r l i := by
  rcases h with ⟨j,e⟩|⟨rfl,g⟩
  · exact .inl ⟨j,e.trans (p.through_eq (e ▸ k))⟩
  exact .inr ⟨rfl,(p.key.mem (z (head_mem g).2.1)).mp g⟩

namespace Weld
variable (A : Weld p s q i r l t m K L F c)
include A


theorem supply : Frame.Subread q s :=
  ⟨A.finish,A.feed.valid,A.feed.same.symm,A.feed.apex.symm ▸ A.new_on,
    fun k => Bool.noConfusion (k.symm.trans A.feed.openEnd)⟩

theorem cut_live : p.Live (.slot i) := by
  rcases A.pivot with ⟨e,g⟩|⟨_,g⟩
  · rw [e]; exact A.old_on.shut A.start (A.closing g)
  exact A.old_on.slot A.start g

theorem post_cut (h : c=true) : i=l := by
  rcases A.pivot with k|k
  · exact (A.post_open h (A.closing k.2)).elim
  exact k.1

theorem post_bare (h : c=true) : s.Bare m := by
  obtain ⟨H,g,_,N,V,E,_⟩ := A.post h
  have k := A.head V H
  have w := (A.clear_iff V).mp N
  have v := (A.shared V).mpr g
  rw [E] at w v k
  have L : s.a.length=m+1 := by rw [A.feed.length,h]; rfl
  have b : m<s.a.length := by omega
  have Z := A.feed.same.symm.key.head b k
  refine ⟨.inr ⟨?_,A.feed.openEnd,?_⟩,Z,mt (A.feed.same.mark b).mp w,L⟩
  · rw [A.feed.apex]; exact (A.feed.same.key.mem b).mpr v
  have := past_le s.a m
  have := past_gt Z.bound
  omega

theorem pivot_tail : TailEvent r K (.slot i) := by
  rcases A.pivot with ⟨e,_⟩|⟨e,g⟩
  · exact .inl (congrArg _ e)
  rw [e] at g ⊢
  exact .inr (A.initial (head_mem g).2.1)

theorem chunk (v : TailEvent r K e) (d : p.Live e) :
    Weld (p.trim e) s (q.trim (e.push F)) i r l t m
      (fun x => K x ∧ x<(p.trim e).a.length)
      (fun y => L y ∧ y<(q.trim (e.push F)).a.length) F c := by
  have H := A.restrict v d
  have G := (A.forward v d).2
  have V := (G.restrict A.finish).same
  have Z : s.a.length ≤ (q.trim (e.push F)).a.length := by
    rw [A.feed.length]
    unfold fed
    split
    · rename_i g
      have b := H.dst.bound (H.image (H.post g).2.2.2.2.1)
      rw [(H.post g).2.2.2.2.2.1] at b
      exact b
    exact H.right.stop
  refine ⟨H,A.pivot.restrict (d.restrict A.start).same H.left.stop ?_,
    ⟨A.feed.valid,A.feed.same.trans (V.down Z),A.feed.apex,A.feed.openEnd,A.feed.length⟩⟩
  intro j
  rcases v with rfl|k
  · rw [d.size A.start,Frame.edge_end _ A.left.col]; exact j
  rw [d.size A.start]; exact Nat.lt_of_le_of_lt (A.src.lo k) (d.edge A.start).1

theorem expand (h : p'.Hide p x) :
    ∃ q', q'.Hide q (F x) ∧ Weld p' s q' i r l t m K L F c := by
  obtain ⟨q',v,w⟩ := A.lift h
  exact ⟨_,v,w,by rw [←h.eq]; exact A.pivot,A.feed.valid,by rw [←v.eq]; exact A.feed.same,
    A.feed.apex,A.feed.openEnd,A.feed.length⟩

#print axioms Weld.chunk
#print axioms Weld.expand

end Weld
end BLBMS
