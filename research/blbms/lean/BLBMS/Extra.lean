import BLBMS.Inflate

namespace BLBMS
set_option autoImplicit false
variable {a b : Graph} {i w r x y z t : Nat} {d : Bool}

theorem leap_slot : slotLt (leap i w r) (leap i w x) (leap i w y) ↔ slotLt r x y := by
  simp [slotLt]

theorem Inflate.slot (p : Inflate a b i w) (q : Slot a r x) :
    Slot b (leap i w r) (leap i w x) := by
  refine ⟨p.col q.col,q.position.imp (congrArg _) ((p.mem q.bound q.col.bound).mpr)⟩

theorem Inflate.link (p : Inflate a b i w) (h : IsHead a x) : Link b (leap i w x) := by
  have q := p.form.link h
  have m := p.owner h.bound h.pos
  have k := (h.ownerCol p.form.scope).bound
  constructor
  · rw [p.parent h,p.goal h]
    exact p.slot q.target
  · rw [p.goal h,m]
    exact leap_lt.mpr q.pastTarget
  · rw [p.parent h,p.goal h,m,leap_eq]
    intro e
    exact p.ends (q.closed e) k (h.parent_lt p.form.scope)
  unfold marked
  rw [p.parent h,p.goal h,p.mark h,m,ne_eq,leap_eq]
  intro g
  exact ⟨(q.donor g).1,p.ends (q.donor g).2 k q.pastTarget⟩

theorem Inflate.ray (p : Inflate a b i w) (h : Ray a x t y d) :
    Ray b (leap i w x) (leap i w t) (leap i w y) d := by
  induction h with
  | stop q => exact .stop (p.slot q)
  | hop e _ ih =>
    rw [←p.goal e] at ih
    rw [←p.mark e]
    exact .hop (p.ishead e) ih

theorem Inflate.seam (p : Inflate a b i w) (h : IsHead a y) (q : Seam a x y) :
    Seam b (leap i w x) (leap i w y) := by
  obtain ⟨z,u,v,l⟩ := q
  unfold Seam
  rw [p.parent h,p.goal h]
  refine ⟨_,_,p.ray v,?_⟩
  simpa only [leap_slot,leap_eq] using l

theorem Inflate.layer (p : Inflate a b i w) (h : x < a.length) :
    Layer b (leap i w x) ∧ Allowed b (leap i w x) := by
  constructor
  · by_cases q : (cell a x).depth = 0
    · exact .inl ((p.depth h).trans q)
    right
    rw [p.owner h q,p.depth h,p.depth (Nat.lt_of_le_of_lt (owner_le a _) h)]
    exact (scope_at p.form.scope h).1.resolve_left q
  rcases vertex h with e|e
  · exact .inl (p.col e).kind
  right
  rw [p.name e,p.owner h e.pos,p.height (e.ownerCol p.form.scope).bound]
  exact (head_scope p.form.scope h e.kind).2

theorem Inflate.result_form (p : Inflate a b i w)
    (A : Form (b.take (i+w))) : Form b := by
  have u : i+w ≤ b.length := by rw [p.len]; have := p.head.bound; omega
  have q := prefix_same u
  refine ⟨scope_of ?_,?_,?_⟩
  · intro x h
    rcases p.cases h with ⟨x',l',rfl⟩|⟨_,k⟩
    · exact p.layer l'
    exact q.key.scope A.scope k
  · intro y h
    rcases p.cases h.bound with ⟨x,k,rfl⟩|⟨_,k⟩
    · exact p.plain ⟨k,(p.kind k).symm.trans h.kind⟩
    rw [← q.eq k]
    exact A.plain (q.symm.key.col k h)
  intro y h
  rcases p.cases h.bound with ⟨x,k,rfl⟩|⟨_,k⟩
  · exact p.link ⟨k,(p.kind k).symm.trans h.kind⟩
  exact q.link A k (q.symm.key.head k h)

theorem Inflate.gap_root (p : Inflate a b i w) (V : IsCol b t)
    (m : NextHead b t x (leap i w y)) (l : i ≤ x) (u : x < i+w) (k : y < a.length) :
    x = i ∧ y = i := by
  have v := (head_mem m.1).1
  have f := m.2.2.1
  have U : i ≤ y := by unfold leap at f; split at f <;> omega
  have q := V.head m.2.1
  have h : IsHead a y := ⟨k,(p.kind k).symm.trans q.kind⟩
  have B := p.owner k h.pos
  rw [owner_equal m.2.1] at B
  have R : t < i := by
    rw [B] at v ⊢
    unfold leap at v ⊢; split <;> split at v <;> omega
  have X : x = i := by
    rcases Nat.eq_or_lt_of_le l with w|w
    · exact w.symm
    have v := ((head_within m.1).right R (Nat.le_of_lt w)).depth
    rw [p.start] at v
    have G := (head_mem m.1).2.2
    have D := p.high w u
    omega
  subst x
  have M := (head_mem m.1).2.2
  rw [p.start] at M
  have P : leap i w i ∈ heads b t := by
    apply head_spec.mpr
    refine ⟨(head_within m.2.1).right ?_ (leap_le.mpr U),?_⟩
    · rw [leap_at]; omega
    rw [p.depth p.head.bound,M]
  have H := m.2.2.2 _ P (by rw [leap_at]; omega)
  exact ⟨rfl,Nat.le_antisymm (leap_le.mp H) U⟩

theorem Inflate.result (p : Inflate a b i w) (s : Coherent a)
    (A : Coherent (b.take (i+w))) (E : Seam b i (i+w)) : Coherent b := by
  have L := p.result_form A.toForm
  have u : i+w ≤ b.length := by rw [p.len];have := p.head.bound;omega
  have q := prefix_same u
  refine ⟨L,?_⟩
  intro t x y K m
  have k := m.2.2.1
  have v := (head_within m.2.1).bound
  rcases Nat.lt_or_ge y (i+w) with h|h
  · have Q := q.symm.key.col (Nat.lt_trans (head_mem m.2.1).1 h) K
    exact q.seam A.toForm (Nat.lt_trans k h) h (A.next Q (q.previous h m))
  obtain ⟨y,W,rfl⟩ := (p.cases v).resolve_right (by omega)
  rcases p.cases (Nat.lt_trans k v) with ⟨x,U,rfl⟩|⟨u,d⟩
  · have Y : IsHead a y := ⟨W,(p.kind W).symm.trans (K.head m.2.1).kind⟩
    have T := Y.ownerCol s.scope
    have Z := p.owner W Y.pos
    rw [owner_equal m.2.1] at Z
    rw [Z] at m
    have M := (p.mem U T.bound).mp m.1
    apply p.seam Y
    apply s.next T
    refine ⟨M,Y.at_owner s.scope,leap_lt.mp k,?_⟩
    intro i r t
    exact leap_le.mp (m.2.2.2 _ ((p.mem (head_within r).bound T.bound).mpr r) (leap_lt.mpr t))
  obtain ⟨rfl,rfl⟩ := p.gap_root K m u d W
  rw [leap_at]
  exact E

end BLBMS
