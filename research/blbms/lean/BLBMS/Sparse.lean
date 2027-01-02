import BLBMS.Widen
namespace BLBMS.Widen
set_option autoImplicit false
variable {a b : Graph} {i w h x y z t : Nat} (p : Widen a b i w)
include p

theorem prev (e : IsHead a x) (k : y < a.length)
    (q : NextHead b (owner b (leap i w x)) (leap i w y) (leap i w x)) :
    NextHead a (owner a x) y x := by
  have C := (e.ownerCol p.form.scope).bound
  rw [p.owner e.bound e.pos] at q
  refine ⟨(p.mem k C).mp q.1,e.at_owner p.form.scope,leap_lt.mp q.2.2.1,?_⟩
  intro z v l
  exact leap_le.mp (q.2.2.2 _ ((p.mem (head_within v).bound C).mpr v) (leap_lt.mpr l))

theorem adjacent (e : IsHead a x) (m : x ≠ i) (n : NextHead a (owner a x) y x) :
    NextHead b (owner b (leap i w x)) (leap i w y) (leap i w x) := by
  have C := (e.ownerCol p.form.scope).bound
  rw [p.owner e.bound e.pos]
  refine ⟨(p.mem (head_within n.1).bound C).mpr n.1,(p.mem e.bound C).mpr n.2.1,
    leap_lt.mpr n.2.2.1,?_⟩
  intro z v l
  rcases p.cases (head_within v).bound with ⟨z,k,rfl⟩|⟨j,k⟩
  · exact leap_le.mpr (n.2.2.2 _ ((p.mem k C).mp v) (leap_lt.mp l))
  have := p.in_gap v j k
  subst z
  have g : y < i := leap_lt.mp (Nat.lt_trans l (by rw [leap_at];exact p.gap))
  have t := n.2.2.2 _ (p.sameGroup v) g
  have : x < i := by omega
  rw [leap_lower this]; omega

theorem leftEq (e : IsHead a x) : BoundLeft a x ↔ BoundLeft b (leap i w x) := by
  constructor
  · rintro ⟨y,n,q⟩
    have m : x ≠ i := by
      rintro rfl
      obtain ⟨_,r⟩ := p.loose n
      have := (q.unique p.form r).2
      contradiction
    refine ⟨_,p.adjacent e m n,?_⟩
    rw [p.parent e,p.goal e]
    exact p.ray q
  rintro ⟨z,n,q⟩
  rcases p.cases (head_within n.1).bound with ⟨y,k,rfl⟩|⟨j,k⟩
  · have m := p.prev e k n
    obtain ⟨_,_,r,_⟩ := p.source.next (e.ownerCol p.form.scope) m
    rw [p.parent e] at q
    exact (m.bound_iff p.source e r).mpr ((p.ray r).unique p.target.toForm q).2
  obtain ⟨rfl,rfl⟩ := p.gap_root ((p.ishead e).ownerCol p.target.scope) n j k e.bound
  rw [p.parent p.head,←p.newParent] at q
  have r := Ray.direct p.target.toForm p.newHead
  have := (r.unique p.target.toForm q).2
  exact (Bool.noConfusion (p.fresh.symm.trans this))

theorem anchor (k : x < a.length) : Anchor a h x ↔ Anchor b (leap i w h) (leap i w x) := by
  rw [Anchor,Anchor,Required,Required,p.face k,p.markEq k]
  rcases vertex k with e|e
  · simp [(p.col e).clear p.target.toForm]
  rw [p.leftEq e,p.after e]

theorem skeleton (E : IsHead a h) : Skeleton a h b (leap i w h) (leap i w) := by
  refine ⟨p.form,p.target.toForm,E,p.ishead E,rfl,fun _ u => (p.face u.1.bound).mp u,
    fun _ u => (p.anchor u.1.1.bound).mp u,?_,fun _ _ _ _ m => leap_lt.mpr m,?_,
    fun _ u => (p.kind u.1.bound).symm,fun _ u => p.markEq u.1.bound,?_,
    fun _ _ e => (p.goal e).symm⟩
  · intro z m
    have u := m.1.1
    rcases p.cases u.bound with ⟨x,k,rfl⟩|⟨j,k⟩
    · exact ⟨_,(p.anchor k).mpr m,rfl⟩
    rcases Nat.eq_or_lt_of_le j with rfl|l
    · exact (p.redundant m.2).elim
    exact (m.1.2 _ (u.right (p.shadow u.1 k) j) (p.hidden l k) p.fresh).elim
  · intro x m
    rw [p.depth m.1.bound,p.depth E.bound]
  intro x _ e
  rw [p.goal e,leap_le]

end BLBMS.Widen
