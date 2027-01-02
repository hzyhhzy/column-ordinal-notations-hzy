import BLBMS.Push
/-! The final position is retained on both sides. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


variable {p q p' q' w : Frame} {e f g : Event}

namespace Thread
variable (A : Thread p q r l t m K L F c)
include A


theorem post_open (h : c=true) : ¬p.Closed r := by
  obtain ⟨_,k,v,_⟩ := A.post h
  have d := last_right k v
  have y := A.start.column.bound
  rintro (g|⟨m,n⟩)
  · omega
  have := A.follow h m.symm
  exact Bool.noConfusion (n.symm.trans this)

theorem tail_last (d : p.Last e) : TailEvent r K e := by
  have H := d.live A.start
  cases e with
  | start i =>
    rcases A.top with h|h
    · have T : p.tip+1=p.a.length := d.1 ▸ d.2.2
      have U := A.left.stop
      have V := A.left.beginLt
      have Z := past_le p.a r
      have := A.left.inside
      have C := A.closing (by omega)
      have := past_gt A.left.col.bound
      have := d.2.1
      rcases C with g|g
      · omega
      exact (Bool.noConfusion (g.2.symm.trans d.2.1))
    exact .inr (show K i by rw [d.1]; exact h)
  | slot i =>
    rcases d with ⟨h,_⟩|⟨g,w,k⟩
    · rw [h]
      exact A.top.imp_left (congrArg _)
    right
    have l' : l ≤ i := by
      rcases A.top with e|e
      · rw [e] at g
        apply Nat.le_of_not_gt
        intro v
        have G := A.left.ends g v
        have J := A.left.inside
        have := past_le p.a r
        have C := A.closing (by omega)
        have := past_gt A.left.col.bound
        rcases C with d|d
        · omega
        exact Bool.noConfusion (d.2.symm.trans w)
      exact Nat.le_trans (A.src.lo e) (Nat.le_of_lt (head_mem g).1)
    change K i
    refine A.src.key l' H.2.2 (H.clear A.start) (.inr (.inl ?_))
    rintro ⟨z,m,t,_⟩
    rw [owner_equal g] at m
    exact Nat.not_le_of_lt t (head_terminal g k m)

theorem end_match (d : p.Last e) : q.Last (e.push F) := by
  have g := A.tail_last d
  cases e with
  | start i =>
    have u : K i := g.resolve_left (by simp)
    have E : F i=q.tip := by rw [d.1,A.apex]
    exact ⟨E,A.lid.trans d.2.1,A.end_at u ((d.live A.start).row.col A.start |>.clear
      A.start.form) d.2.2⟩
  | slot i =>
    rcases d with ⟨h,w⟩|⟨h,w,k⟩
    · exact .inl ⟨by rw [h,A.apex],A.lid.trans w⟩
    have H := A.start.column.head h
    have u : K i := g.resolve_left (fun t => H.not_col ((Event.slot.inj t).symm ▸ A.left.col))
    have U := (A.keeps_slot (.inr u) (show Slot p.a p.tip i from ⟨A.start.column,.inr h⟩)).2
    have N := U.mem (U.lt_end (A.head u H)).1
    rw [←A.apex] at N
    exact .inr ⟨N,A.lid.trans w,A.full u k⟩

theorem bare (h : p.Bare i) : q.Bare (F i) := by
  obtain ⟨d,g,w,k⟩ := h
  have u : K i := (A.tail_last d).resolve_left
    (fun t => g.not_col ((Event.slot.inj t).symm ▸ A.left.col))
  exact ⟨A.end_match d,A.head u g,(A.clear_iff u).mp w,(A.end_at u w k.symm).symm⟩

theorem tail_row (h : TailEvent r K e) (v : p.Live e) :
    e.base p.a=r ∨ K (e.base p.a) := by
  rcases h with rfl|k
  · exact .inl A.left.col.site_eq
  cases e with
  | start => exact .inr k
  | slot i =>
    rcases vertex v.2.2 with g|g
    · exact .inr (by rw [Event.base,g.site_eq]; exact k)
    rw [Event.base,g.site_eq]; exact A.row_head k g

theorem launch : l<past p.a r → l ∈ heads p.a r := by
  intro h
  have V : Within p.a r l := ⟨A.left.beginLt,h⟩
  have := V.depth
  have := A.left.first V.bound
  exact head_spec.mpr ⟨V,by omega⟩

end Thread
end BLBMS
