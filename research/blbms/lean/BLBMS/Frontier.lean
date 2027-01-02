import BLBMS.Covered
/-! Classify the missing partners after inserting a whole block. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {d : Nat}

theorem Need.stage_within (p : Need a i) (u : i < x) (h : x < (fillData a i).staged.length) :
    Within (fillData a i).staged i x := by
  refine ⟨u,(past_spec u h).mpr ?_⟩
  rw [p.staged_len] at h
  intro y v w
  have k := Nat.lt_of_le_of_lt w h
  rw [←p.stage_win.depth (Nat.lt_succ_self _),p.retains.eq k]
  exact p.raised v k

theorem Need.stage_mem (p : Need a i) : i ∈ heads (fillData a i).staged (owner a i) :=
  (p.stage_win.mem (Nat.lt_succ_self _)).mp (p.head.at_owner p.scope)

theorem Need.stage_missing (p : Need a i) (m : Missing (fillData a i).staged x y) :
    y ∈ heads (fillData a i).staged (owner a i) ∧ y < i := by
  have u : i < x := m.pending p.stage_coherent.toForm p.stage_processed
  have H := p.stage_within u m.head.bound
  have k := p.step_eq
  obtain ⟨j,L,U,rfl⟩ := p.mount.late (by rw [k]; exact Nat.le_of_lt u) m.head.bound
  have e : IsHead (fillData a i).source j :=
    ⟨U,(p.mount.kind L U).symm.trans m.head.kind⟩
  have q := p.body (Nat.lt_of_le_of_ne L (by omega)) e
  have r : Port (fillData a i).source (parent a i) (scan a i) j := .inr (.inr (.inr L))
  rcases r.next p.source_open p.source_done.toForm e with v|v|v
  · exact (p.paste.external_covered p.source_done L e q m v.1).elim
  · have w := m.mem
    rw [p.trans.parent L e q.addr,v,p.trans.start] at w
    refine ⟨w,?_⟩
    have B := p.stage_coherent.past_earlier m.head (m.slot p.stage_coherent.toForm) m.lt
    have A := (m.head.attached p.stage_coherent.scope).1
    have J := H.2
    rcases Nat.lt_trichotomy y i with g|g|g
    · exact g
    · subst y; omega
    have := head_disjoint p.stage_mem w g
    have := past_gt (head_within w).bound
    omega
  exact (p.paste.internal_covered p.source_done L e q m v).elim

theorem Inflate.reflect_missing (p : Inflate a b i d) (e : x < a.length) (h : y < a.length)
    (m : Missing b (leap i d x) (leap i d y)) : Missing a x y := by
  have q : IsHead a x := ⟨e,(p.kind e).symm.trans m.head.kind⟩
  have g := m.mem
  have l := m.lt
  rw [p.parent q] at g
  rw [p.parent q,p.goal q,leap_slot] at l
  refine ⟨q,(p.mem h (p.form.link q).target.col.bound).mp g,l,?_⟩
  intro j v u w
  apply m.absent (j:=leap i d j)
  · rw [p.owner e q.pos]
    exact (p.mem (head_within v).bound (q.ownerCol p.form.scope).bound).mpr v
  · exact leap_lt.mpr u
  rw [p.parent q]
  exact p.ray w

theorem Inflate.no_interior (p : Inflate a b i d) (h : y ∈ heads b (leap i d r))
    (u : i ≤ y) (v : y < i+d) : y = i := by
  have w := (head_mem h).1
  have A : leap i d r < i := by unfold leap at w ⊢; split at w <;> split <;> omega
  rcases Nat.eq_or_lt_of_le u with k|k
  · exact k.symm
  have B := ((head_within h).right A (Nat.le_of_lt k)).depth
  rw [p.start] at B
  have D := p.high k v
  have G := (head_mem h).2.2
  omega

theorem Need.output_missing (p : Need a i) (m : Missing (fillData a i).output x y) :
    (y ∈ heads (fillData a i).output (owner a i) ∧ y ≤ i) ∨
      ∃ j k, Missing a j k ∧ y = leap i (fillData a i).width k := by
  have V := p.inflation
  rcases V.cases m.head.bound with ⟨j,e,rfl⟩|⟨_,u⟩
  · rcases V.cases (head_within m.mem).bound with ⟨k,h,rfl⟩|⟨v,w⟩
    · exact .inr ⟨j,k,V.reflect_missing e h m,rfl⟩
    have H : IsHead a j := ⟨e,(V.kind e).symm.trans m.head.kind⟩
    have g := m.mem
    rw [V.parent H] at g
    rw [V.no_interior g v w]
    exact .inl ⟨(p.retains.key.mem (Nat.lt_add_of_pos_right p.width_pos)).mp
      p.stage_mem,Nat.le_refl _⟩
  obtain ⟨h,l⟩ := p.stage_missing
    (p.retains.symm.missing p.output.toForm p.stage_coherent.toForm m u)
  exact .inl ⟨(p.retains.key.mem (by omega : y < i+(fillData a i).width)).mp h,Nat.le_of_lt l⟩

#print axioms Need.stage_missing
#print axioms Need.output_missing
end BLBMS
