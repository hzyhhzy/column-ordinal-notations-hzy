import BLBMS.Deliver
/-! Follow a terminal star all the way to its first unstarred source. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool}


variable {p q p' q' w : Frame} {e f g : Event}


theorem IsHead.ultimate (s : Form a) {x : Nat} (h : IsHead a x) :
    ∃ r l, Ray a x r l true ∧ ¬marked a l := by
  by_cases v : marked a x
  · have g := s.dest_lt h
    obtain ⟨r,l,q,m⟩ := (s.donor h v).1.ultimate s
    exact ⟨_,_,Ray.hop_star h v q,m⟩
  exact ⟨_,_,Ray.stop (h.slot s.scope),v⟩
termination_by x

structure Donating (p : Frame) (m r l : Nat) : Prop extends Frame.AtHead p m where
  star : marked p.a m
  chain : Ray p.a m r l true
  end_clear : ¬marked p.a l

theorem Frame.Star.donates (v : p.Star m) (s : p.Ok) : ∃ r l, Donating p m r l := by
  obtain ⟨r,l,q,u⟩ := v.2.1.ultimate s.form
  exact ⟨_,_,⟨s,v.2.1,v.1⟩,v.2.2,q,u⟩


namespace Donating
variable (D : Donating p m r l)
include D


theorem source : IsHead p.a l := D.chain.targetHead D.ok.form D.head
theorem owns : owner p.a l=r := D.chain.finish.actual D.source
theorem oldmem : l ∈ heads p.a r := D.chain.finish.mem (D.chain.finish.lt_end D.source).1
theorem tgt : owner p.a m=p.tip := D.last.base_head D.ok D.head
theorem distinct : site p.a m ≠ r := by
  intro h
  have U := D.head.slot D.ok.form.scope
  rw [←D.head.site_eq,h] at U
  exact D.end_clear ((D.chain.local_eq D.ok.form U).1 ▸ D.star)
theorem earlier : r ∈ visible p.a p.tip := by
  have H := (D.chain.origin D.ok.form).resolve_left (fun u => D.distinct u.1)
  rwa [D.head.site_eq,D.tgt] at H
theorem finished : past p.a l≤p.tip := by
  rw [←D.tgt]
  exact D.chain.marked_before D.ok.form D.head (fun e => D.distinct (D.head.site_eq.trans e))
theorem size : l<m :=
  Nat.lt_trans (Nat.lt_of_lt_of_le (past_gt D.source.bound) D.finished) D.lt

theorem was : p.Live (.slot l) := (D.last.live D.ok).ray D.ok D.chain
omit D in theorem zone : (p.block l).a.length=past p.a l :=
  List.length_take.trans (Nat.min_eq_left (past_le _ _))
theorem row : (p.block l).tip=r := D.chain.finish.site_eq
omit D in theorem left : Same p.a (p.block l).a (past p.a l) := (prefix_same (past_le _ _)).symm
theorem left_root : Cap (p.block l).a r l := by
  obtain ⟨v,w⟩ := D.was.whole D.ok D.source
  have h := past_gt D.source.bound
  have A := (left (p:=p) (l:=l)).key.head h D.source
  rw [←D.row]
  exact Frame.AtHead.cap_of ⟨v.right,A,w⟩ (mt ((left (p:=p) (l:=l)).mark h).mpr D.end_clear)

theorem right_root : Cap (p.dropStar m).a p.tip m := D.drop.1.cap_of D.drop.2.1

theorem past_in_prev : (p.beforeAt m).Live (.slot l) ∧
    (p.beforeAt m).block l=p.block l := by
  have g := D.previous
  have k := g.same
  have u : past p.a l<(p.beforeAt m).a.length := by
    rw [D.prefix_len]; exact Nat.lt_of_le_of_lt D.finished D.lt
  have f := Nat.lt_trans (past_gt D.source.bound) u
  refine ⟨D.prev.all D.was (.inl ?_),?_⟩
  · rw [Event.base,D.chain.finish.site_eq,D.last.base D.ok]
    exact (visible_mem.mp D.earlier).1
  rw [Frame.block,Frame.block,←k.key.past_eq u,←k.key.site_eq f,(k.down (Nat.le_of_lt u)).take]

end Donating
end BLBMS
