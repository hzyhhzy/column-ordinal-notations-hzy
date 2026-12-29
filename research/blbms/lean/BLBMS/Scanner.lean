import BLBMS.Window

/-! The implementation recomputes the root cursor on a prefix with
the current goal erased. No assumption about the unread suffix is used. -/
namespace BLBMS
set_option autoImplicit false

structure ReadAt (a b : Graph) (i : Nat) extends Window a b (i+1) where
  eq : ∀ ⦃j⦄, j < i → cell a j = cell b j

variable {a b : Graph} {t r i j x d k : Nat}

def masked (a : Graph) (i : Nat) := forScan (a.take i) (cell a i)

theorem masked_eq (l : i < a.length) : ReadAt a (masked a i) i := by
  have d : (a.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt l)]
  have z : (masked a i).length = i+1 := by simp [masked,forScan,d]
  have e : ∀ ⦃j⦄, j < i → cell a j = cell (masked a i) j := by
    intro j h
    unfold masked forScan cell
    rw [List.getElem?_append_left (by omega)]
    simp [h]
  have f : cell (masked a i) i = {cell a i with goal := 0} := by
    unfold masked forScan cell
    rw [List.getElem?_append_right (by omega)]
    simp only [d,Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
  refine ⟨⟨l,Nat.le_of_eq z.symm,?_,?_⟩,e⟩ <;>
    intro j h <;> rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|m
  · rw [f]
  · rw [e m]
  · rw [f]
  · rw [e m]

theorem ReadAt.star (p : ReadAt a b i) (s : Form a)
    {n m j : Nat} (h : j < i) (l : j < n) (u : j < m) (e : IsHead a j) :
    allStar a r n j = allStar b r m j := by
  induction n generalizing m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [allStar,allStar,← p.eq h,← p.own (by omega : j < i+1)]
      by_cases q : marked a j
      · have v := s.dest_lt e
        have g := ih (j := dest a j) (m := m) (by omega) (by omega) (by omega) (s.donor e q).1
        unfold dest at g
        simp only [g]
      unfold marked at q
      simp [q]

theorem ReadAt.matches (p : ReadAt a b i) (s : Form a) (h : IsCol a t) :
    partners a r t i = partners b r t i := by
  apply Asc.congr (asc_partners _ _ _ _) (asc_partners _ _ _ _)
  intro j
  simp only [partners,List.mem_filter,Bool.and_eq_true_iff,decide_eq_true_eq]
  by_cases e : j < i
  · rw [← p.mem (by omega : j < i+1)]
    exact and_congr_right fun l => and_congr_right fun _ => by
      rw [p.star s e (h.head l).bound (Nat.lt_of_lt_of_le (by omega) p.right) (h.head l)]
  simp [e]

/-- The cursor as calculated against the whole graph. -/
def Cursor (a : Graph) (i d : Nat) :=
  Slot a (parent a i) d ∧ slotLe (parent a i) d (dest a i) ∧
    rank a (parent a i) d = countAt a (parent a i) (owner a i) i

theorem Processed.cursor (p : Processed a i) (s : Coherent a) (e : IsHead a i) :
    Cursor a i (scan a i) := by
  have L := p.no_overrun s (e.ownerCol s.scope) (e.at_owner s.scope) (Ray.direct s.toForm e)
  have M := (s.link e).target
  have U : Slot a (parent a i) (scan a i) := M.col.atRank _
  have w : rank a (parent a i) (scan a i) = countAt a (parent a i) (owner a i) i :=
    rank_atRank (Nat.le_trans L (rank_le _ _ _))
  exact ⟨U,(U.rank_le M).mp (Nat.le_trans (Nat.le_of_eq w) L),w⟩

theorem Cursor.lt (c : Cursor a i d) (s : Form a) (e : IsHead a i) :
    d < owner a i := by
  rcases c.2.1 with m|m
  · exact m ▸ (s.link e).pastTarget
  exact Nat.lt_of_lt_of_le (past_gt c.1.bound) (s.past_earlier e c.1 m)

theorem Cursor.whole (c : Cursor a i d) (s : Form a) (e : IsHead a i)
    (u : d = parent a i) : past a (parent a i) ≤ owner a i := by
  exact (s.link e).closed (c.2.1.resolve_right (fun l => l.1 u) |>.symm.trans u)

theorem ReadAt.scanned (p : ReadAt a b i) (s : Form a) (e : IsHead a i)
    (c : Cursor a i d) : scan b i = d := by
  have l := c.lt s e
  have u := (e.attached s.scope).1
  have v : d < i+1 := by omega
  have w : rank a (parent a i) d = rank b (parent a i) d := by
    rcases c.1.position with h|h
    · rw [h,rank_end,rank_end,p.whole (Nat.lt_of_le_of_lt (c.whole s e h) (by omega))]
    exact p.rank_head v h
  have g := p.matches (r := parent a i) s (e.ownerCol s.scope)
  change atRank b (parent b i) (countAt b (parent b i) (owner b i) i) = d
  rw [← p.root (Nat.lt_succ_self i),← p.own (Nat.lt_succ_self i),countAt,← g]
  rw [show (partners a (parent a i) (owner a i) i).length =
    rank b (parent a i) d from c.2.2.symm.trans w]
  exact (p.slot v c.1).at_rank

theorem disagree_iff (e : IsHead a i) :
    disagrees a i ↔ scan (masked a i) i ≠ dest a i := by
  dsimp only [disagrees]
  rw [take_cell a (Nat.lt_succ_self i),List.take_take,Nat.min_eq_left (Nat.le_succ _)]
  simp [e.kind,masked,dest]

theorem disagree_head (l : i < a.length) (k : disagrees a i) : IsHead a i := by
  refine ⟨l,?_⟩
  dsimp only [disagrees] at k
  rw [take_cell a (Nat.lt_succ_self i)] at k
  exact Bool.not_eq_true _ |>.mp (by
    intro h
    simp [h] at k)

theorem Processed.agrees (p : Processed a i) (s : Coherent a) (e : IsHead a i) :
    ¬disagrees a i ↔ Counted a (owner a i) i := by
  have c := p.cursor s e
  rw [disagree_iff e,(masked_eq e.bound).scanned s.toForm e c,Classical.not_not]
  constructor
  · intro u
    apply p.here s (e.ownerCol s.scope) (e.at_owner s.scope)
    rw [← c.2.2,u]
  intro v
  exact c.1.by_rank (s.link e).target (c.2.2.trans (Counted.direct s.toForm v e))

theorem processed_of_agree (s : Coherent a) (i : Nat)
    (h : ∀ j, j < i → ¬disagrees a j) : Processed a i := by
  induction i with
  | zero => intro t x _ _ l; omega
  | succ i ih =>
    have p := ih (fun j e => h j (by omega))
    intro t x k e u
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|v
    · rw [← owner_equal e]
      exact (p.agrees s (k.head e)).mp (h x (by omega))
    exact p k e v

theorem processed_iff (s : Coherent a) :
    check a = .done ↔ Processed a a.length := by
  rw [no_mismatch,mismatch_none]
  refine ⟨processed_of_agree s _,fun p i l u => ?_⟩
  have e := disagree_head l u
  exact (Processed.agrees (p.mono (Nat.le_of_lt l)) s e).mpr
    (p (e.ownerCol s.scope) (e.at_owner s.scope) l) u

structure Finished (a : Graph) : Prop extends Coherent a where
  done : check a = .done

theorem Finished.processed (s : Finished a) : Processed a a.length :=
  (processed_iff s.toCoherent).mp s.done

theorem Finished.counted (s : Finished a) (e : IsHead a i) : Counted a (owner a i) i :=
  s.processed (e.ownerCol s.scope) (e.at_owner s.scope) e.bound

theorem Finished.bridge (s : Finished a) (e : IsHead a i) (h : Slot a r x)
    {z : Nat} {b : Bool} (q : Ray a i r z b) (l : slotLt r x z) :
    let y := matchAt a r (owner a i) i x
    y ∈ heads a (owner a i) ∧ y < i ∧ Ray a y r x true := by
  apply (s.processed.mono (Nat.le_of_lt e.bound)).bridge s.toForm (e.ownerCol s.scope) h
  rw [s.counted e q]
  exact (h.rank_lt q.finish).mpr l

end BLBMS
