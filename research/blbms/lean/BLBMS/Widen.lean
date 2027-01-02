import BLBMS.WholeSteps
/-! The new interval in a completion is headed by one redundant
star, immediately followed by the original request. -/
namespace BLBMS
set_option autoImplicit false

structure Widen (a b : Graph) (i w : Nat) : Prop extends Inflate a b i w where
  source : Coherent a
  target : Coherent b
  win : Window a b (i+1)
  fresh : marked b i
  loose : ∀ ⦃x⦄, NextHead a (owner a i) x i → ∃ z, Ray a x (parent a i) z true

variable {a b : Graph} {i w x y z h t : Nat}

theorem Need.widen (p : Need a i) : Widen a (fillData a i).output i (fillData a i).width := by
  have k := Nat.lt_add_of_pos_right (n := i) p.width_pos
  have j := p.retains.key.down k
  have q := p.stage_win
  refine ⟨p.inflation,p.toCoherent,p.output,⟨q.left,j.right,?_,?_⟩,
    (p.retains.mark k).mp p.stage_star,?_⟩
  · exact fun _ m => (q.depth m).trans (j.depth m)
  · exact fun _ m => (q.addr m).trans (j.addr m)
  intro x m
  obtain ⟨z,u,_⟩ := p.toward m
  exact ⟨_,u⟩

theorem leap_out (x i w : Nat) : leap i w x < i ∨ i+w ≤ leap i w x := by
  unfold leap; split <;> omega

theorem Window.next (p : Window a b t) (m : y < t) (e : NextHead b z x y) :
    NextHead a z x y := by
  refine ⟨(p.mem (Nat.lt_trans e.2.2.1 m)).mpr e.1,(p.mem m).mpr e.2.1,e.2.2.1,?_⟩
  intro k g u
  rcases Nat.lt_or_ge k y with l|l
  · exact e.2.2.2 _ ((p.mem (Nat.lt_trans l m)).mp g) u
  exact l

namespace Widen
variable (p : Widen a b i w)
include p

theorem newHead : IsHead b i := p.win.head (Nat.lt_succ_self _) p.head

theorem newCol : owner b i = leap i w (owner a i) := by
  rw [leap_lower (p.head.attached p.form.scope).1,p.win.own (Nat.lt_succ_self _)]

theorem newParent : parent b i = leap i w (parent a i) := by
  rw [leap_lower (Nat.lt_trans (p.head.parent_lt p.form.scope)
    (p.head.attached p.form.scope).1),p.win.root (Nat.lt_succ_self _)]

theorem gap : i < i+w := Nat.lt_add_of_pos_right p.width

theorem endgap : past b i = i+w := by
  have L := p.bound p.head.bound
  have D := p.depth p.head.bound
  rw [leap_at] at L D
  apply Nat.le_antisymm (past_min p.gap L (by rw [D,p.start]; exact Nat.le_refl _))
  apply Nat.le_of_not_lt
  intro g
  have := p.high (past_gt p.newHead.bound) g
  have := past_depth (Nat.lt_trans g L)
  have := p.start
  omega

theorem hidden (j : i < z) (k : z < i+w) : Within b i z := ⟨j,p.endgap.symm ▸ k⟩

theorem disjoint (l : i ≤ z) (m : z < i+w) : ¬Within b z (leap i w y) := by
  have n : past b z ≤ i+w := by
    rcases Nat.eq_or_lt_of_le l with rfl|u
    · exact Nat.le_of_eq p.endgap
    exact Nat.le_trans (p.hidden u m).nested (Nat.le_of_eq p.endgap)
  rintro ⟨j,k⟩
  have := leap_out y i w
  omega

theorem shadow (l : leap i w h < z) (k : z < i+w) : leap i w h < i := by
  have := p.width
  have := leap_out h i w
  omega

theorem in_gap (e : z ∈ heads b (leap i w t)) (l : i ≤ z) (m : z < i+w) : z = i := by
  rcases Nat.eq_or_lt_of_le l with rfl|j
  · rfl
  have := (head_within e).right (p.shadow (head_within e).1 m) (Nat.le_of_lt j)
  have e' := (head_mem e).2.2
  have := this.depth
  have := (p.hidden j m).depth
  omega

theorem sameGroup (e : i ∈ heads b (leap i w t)) : i ∈ heads a t := by
  have D := owner_equal e
  rw [p.newCol,leap_eq] at D
  rw [←D]; exact p.head.at_owner p.form.scope

theorem after (e : IsHead a x) : Later a x ↔ Later b (leap i w x) := by
  have C := e.ownerCol p.form.scope
  rw [Later,Later,p.owner e.bound e.pos,p.parent e]
  constructor
  · rintro ⟨y,v,l,r⟩
    exact ⟨_,(p.mem (head_within v).bound C.bound).mpr v,leap_lt.mpr l,
      (p.parent (C.head v)).trans (congrArg _ r)⟩
  rintro ⟨z,v,l,r⟩
  rcases p.cases (head_within v).bound with ⟨y,k,rfl⟩|⟨j,k⟩
  · have V := (p.mem k C.bound).mp v
    rw [p.parent (C.head V),leap_eq] at r
    exact ⟨_,V,leap_lt.mp l,r⟩
  have := p.in_gap v j k
  subst z
  rw [p.newParent,leap_eq] at r
  exact ⟨_,p.sameGroup v,leap_lt.mp (Nat.lt_trans l (by rw [leap_at];exact p.gap)),r⟩

theorem looseNew : ¬ BoundLeft b i := by
  rintro ⟨y,n,q⟩
  have O := p.win.own (Nat.lt_succ_self i)
  rw [←O] at n
  obtain ⟨z,r⟩ := p.loose (p.win.next (Nat.lt_succ_self _) n)
  rw [←p.win.root (Nat.lt_succ_self _)] at q
  have := (q.unique p.target.toForm (p.fixed.ray p.form r n.2.2.1)).2
  contradiction

theorem redundant : ¬Required b i := by
  have N := p.ishead p.head
  have L : Later b i := by
    refine ⟨leap i w i,?_,by rw [leap_at]; exact p.gap,?_⟩
    · rw [p.newCol,← p.owner p.head.bound p.head.pos]
      exact N.at_owner p.target.scope
    rw [p.newParent,p.parent p.head]
  exact fun q => q.elim (fun u => u p.fresh) fun v =>
    v.elim (fun m => m L) p.looseNew

theorem markEq (l : x < a.length) : marked a x ↔ marked b (leap i w x) := by
  rcases vertex l with e|e
  · exact iff_of_false (e.clear p.form) ((p.col e).clear p.target.toForm)
  rw [marked,marked,p.mark e]

theorem face (H : x < a.length) : Face a h x ↔ Face b (leap i w h) (leap i w x) := by
  constructor
  · intro g
    refine ⟨(p.within H).mpr g.1,?_⟩
    intro z e m u
    rcases p.cases e.bound with ⟨y,k,rfl⟩|⟨l,v⟩
    · exact g.2 _ ((p.within k).mp e) ((p.within H).mp m) ((p.markEq k).mpr u)
    exact p.disjoint l v m
  intro g
  exact ⟨(p.within H).mp g.1,fun _ l m u =>
    g.2 _ ((p.within l.bound).mpr l) ((p.within H).mpr m) ((p.markEq l.bound).mp u)⟩

end Widen
end BLBMS
