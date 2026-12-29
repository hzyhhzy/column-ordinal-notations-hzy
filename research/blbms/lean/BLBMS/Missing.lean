import BLBMS.Insert
import BLBMS.Frozen
/-! A missing partner is a request that cannot have been processed yet. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


/-- A root head before the intended target, still lacking a preceding
all-star partner in the requesting column. -/
structure Missing (a : Graph) (x y : Nat) : Prop where
  head : IsHead a x
  mem : y ∈ heads a (parent a x)
  lt : slotLt (parent a x) y (dest a x)
  absent : ∀ ⦃j⦄, j ∈ heads a (owner a x) → j < x → Ray a j (parent a x) y true → False

theorem Missing.slot (m : Missing a x y) (s : Form a) : Slot a (parent a x) y :=
  ⟨(s.link m.head).target.col,.inr m.mem⟩

theorem Missing.early (m : Missing a x y) (s : Form a) : y < owner a x :=
  Nat.lt_of_lt_of_le (past_gt (m.slot s).bound) (s.past_earlier m.head (m.slot s) m.lt)

theorem Missing.before (m : Missing a x y) (s : Form a) : y < x :=
  Nat.lt_trans (m.early s) (m.head.attached s.scope).1

theorem Missing.pending (m : Missing a x y) (s : Form a) (r : Processed a i) : i ≤ x := by
  apply Nat.le_of_not_gt
  intro l
  have o := m.head.ownerCol s.scope
  have q := r o (m.head.at_owner s.scope) l (Ray.direct s m.head)
  obtain ⟨u,h,b⟩ := (r.mono (Nat.le_of_lt l)).bridge s o (m.slot s)
    (q.symm ▸ ((m.slot s).rank_lt (s.link m.head).target).mpr m.lt :
      rank a (parent a x) y < countAt a (parent a x) (owner a x) x)
  exact m.absent u h b

theorem Need.missing (p : Need a i) : Missing a i (scan a i) := by
  refine ⟨p.head,p.mem,p.earlier,?_⟩
  intro j u l q
  exact Nat.ne_of_lt (partner_le p.toForm p.prior (p.head.ownerCol p.scope) u l q)
    p.cursor.2.2

theorem Same.missing (s : Form a) (t : Form b) (w : Same a b n)
    (m : Missing a x y) (l : x < n) : Missing b x y := by
  refine ⟨w.key.head l m.head,?_,?_,?_⟩
  · rw [←w.key.root l,←w.key.mem (Nat.lt_trans (m.before s) l)]
    exact m.mem
  · rw [←w.key.root l,←w.dest l]
    exact m.lt
  intro j u k q
  rw [←w.key.own l,←w.key.mem (Nat.lt_trans k l)] at u
  rw [←w.key.root l] at q
  exact m.absent u k (w.symm.ray t q (Nat.lt_trans k l))

theorem Need.stage_processed (p : Need a i) : Processed (fillData a i).staged (i+1) := by
  apply processed_of_agree p.stage_coherent
  intro j h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|l
  · have e := p.stage_win.head (Nat.lt_succ_self _) p.head
    have g : ReadAt a (fillData a j).staged j := ⟨p.stage_win,fun _ w => p.staged_same.eq w⟩
    have q : ReadAt a (masked (fillData a j).staged j) j := by
      have k := masked_eq e.bound
      refine ⟨?_,fun _ v => (g.eq v).trans (k.eq v)⟩
      exact ⟨g.left,k.right,fun _ v => (g.depth v).trans (k.depth v),
        fun _ v => (g.addr v).trans (k.addr v)⟩
    rw [disagree_iff e,p.stage_dest,q.scanned p.toForm p.head p.cursor]
    exact fun h => h rfl
  rw [←p.staged_same.disagree l]
  exact (mismatch_spec.mp p.mismatch).2.2 _ l

theorem Need.after (p : Need a i) (q : Need (fillData a i).output j) : i < j := by
  have h := p.width_pos
  have l := q.missing
  apply Nat.lt_of_not_ge
  intro u
  have g := p.retains.symm.missing p.output.toForm p.stage_coherent.toForm l (by omega)
  exact Nat.not_le_of_lt (g.pending p.stage_coherent.toForm p.stage_processed) u


#print axioms Need.missing
#print axioms Missing.pending
#print axioms Need.after
end BLBMS
