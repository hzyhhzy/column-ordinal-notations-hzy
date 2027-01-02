import BLBMS.Coherence

/-! Zero-based ranks in columns. List.idxOf also works for the end,
because no column vertex belongs to its own list of heads. -/
namespace BLBMS
set_option autoImplicit false

def Asc (l : List Nat) : Prop := l.Pairwise (· < ·)

variable {l m : List Nat} {a : Graph} {r t x y i j k : Nat}

theorem Asc.nodup (s : Asc l) : l.Nodup :=
  List.Pairwise.imp (fun u => Nat.ne_of_lt u) s

theorem Asc.get (s : Asc l) (h : i < l.length) (k : j < l.length) (u : i < j) :
    l[i] < l[j] := List.pairwise_iff_getElem.mp s i j h k u

theorem Asc.idx (s : Asc l) (p : x ∈ l) (q : y ∈ l) :
    l.idxOf x < l.idxOf y ↔ x < y := by
  have h := List.idxOf_lt_length_of_mem p
  have k := List.idxOf_lt_length_of_mem q
  constructor
  · intro g
    simpa only [List.getElem_idxOf] using s.get h k g
  intro g
  rcases Nat.lt_trichotomy (l.idxOf x) (l.idxOf y) with w|w|w
  · exact w
  · have z : x = y := by
      calc
        x = l[l.idxOf x] := (List.getElem_idxOf h).symm
        _ = l[l.idxOf y] := by simp [w]
        _ = y := List.getElem_idxOf k
    omega
  have v : y < x := by simpa only [List.getElem_idxOf] using s.get k h w
  omega

theorem Asc.count (s : Asc l) (p : x ∈ l) :
    l.idxOf x = (l.filter fun i => i < x).length := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    obtain ⟨r,q⟩ := List.pairwise_cons.mp s
    rcases List.mem_cons.mp p with g|g
    · subst y
      have z : (l.filter fun i => i < x) = [] :=
        List.filter_eq_nil_iff.mpr fun j h k =>
          Nat.lt_asymm (r j h) (of_decide_eq_true k)
      simp [z]
    have c := r x g
    have f : (y == x) = false := by simp [Nat.ne_of_lt c]
    simp [List.idxOf_cons,f,c,ih q g]

theorem Asc.congr (s : Asc l) (u : Asc m) (p : ∀ i, i ∈ l ↔ i ∈ m) : l = m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons j m => exact (List.not_mem_nil ((p j).mpr (.head _))).elim
  | cons i l ih =>
    cases m with
    | nil => exact (List.not_mem_nil ((p i).mp (.head _))).elim
    | cons j m =>
      have b := List.pairwise_cons.mp s
      have c := List.pairwise_cons.mp u
      have e : i = j := by
        rcases List.mem_cons.mp ((p i).mp (.head _)) with e|e
        · exact e
        rcases List.mem_cons.mp ((p j).mpr (.head _)) with f|f
        · exact f.symm
        exact (Nat.lt_asymm (b.1 _ f) (c.1 _ e)).elim
      subst j
      congr 1
      apply ih b.2 c.2
      intro k
      by_cases e : k = i
      · subst k
        exact iff_of_false (fun r => (Nat.lt_irrefl _ (b.1 i r)))
          (fun r => (Nat.lt_irrefl _ (c.1 i r)))
      simpa only [List.mem_cons,or_iff_right e] using p k

theorem asc_interval (i j : Nat) : Asc (interval i j) := by
  apply List.pairwise_iff_getElem.mpr
  intro x y h p q
  simpa [interval] using q

theorem asc_heads (a : Graph) (r : Nat) : Asc (heads a r) :=
  List.Pairwise.filter _ (asc_interval _ _)

theorem asc_partners (a : Graph) (r t i : Nat) : Asc (partners a r t i) :=
  List.Pairwise.filter _ (asc_heads _ _)

theorem end_not (a : Graph) (r : Nat) : r ∉ heads a r :=
  fun h => Nat.lt_irrefl _ (head_mem h).1

def rank (a : Graph) (r x : Nat) := (heads a r).idxOf x
def atRank (a : Graph) (r k : Nat) := (heads a r)[k]?.getD r
def countAt (a : Graph) (r t i : Nat) := (partners a r t i).length

theorem rank_le (a : Graph) (r x : Nat) : rank a r x ≤ (heads a r).length :=
  List.idxOf_le_length

@[simp] theorem rank_end (a : Graph) (r : Nat) :
    rank a r r = (heads a r).length := List.idxOf_eq_length (end_not a r)

theorem rank_lt (p : x ∈ heads a r) : rank a r x < (heads a r).length :=
  List.idxOf_lt_length_of_mem p

theorem atRank_of_lt (h : k < (heads a r).length) :
    atRank a r k = (heads a r)[k] := by
  rw [atRank,List.getElem?_eq_getElem h]; rfl

theorem atRank_mem (h : k < (heads a r).length) : atRank a r k ∈ heads a r := by
  rw [atRank_of_lt h]; exact List.getElem_mem h

theorem IsCol.atRank (p : IsCol a r) (k : Nat) : Slot a r (BLBMS.atRank a r k) := by
  rcases Nat.lt_or_ge k (heads a r).length with h|h
  · exact ⟨p,.inr (atRank_mem h)⟩
  rw [BLBMS.atRank,List.getElem?_eq_none h]
  exact p.slot

theorem rank_atRank (h : k ≤ (heads a r).length) : rank a r (atRank a r k) = k := by
  rcases Nat.eq_or_lt_of_le h with rfl|p
  · simp [atRank]
  rw [atRank_of_lt p]
  exact (asc_heads _ _).nodup.idxOf_getElem _ _

theorem Slot.at_rank (p : Slot a r x) : atRank a r (rank a r x) = x := by
  rcases p.position with rfl|m
  · simp [atRank]
  rw [atRank_of_lt (rank_lt m)]
  exact List.getElem_idxOf (rank_lt m)

theorem Slot.by_rank (p : Slot a r x) (q : Slot a r y) (k : rank a r x = rank a r y) :
    x = y := p.at_rank.symm.trans ((congrArg (atRank a r) k).trans q.at_rank)

theorem Slot.rank_lt (p : Slot a r x) (q : Slot a r y) :
    rank a r x < rank a r y ↔ slotLt r x y := by
  rcases p.position with rfl|m
  · have := rank_le a x y
    rw [rank_end]
    unfold slotLt; omega
  have n := (Nat.ne_of_lt (head_mem m).1).symm
  rcases q.position with rfl|u
  · rw [rank_end]
    exact iff_of_true (BLBMS.rank_lt m) ⟨n,.inl rfl⟩
  have k := (Nat.ne_of_lt (head_mem u).1).symm
  simp only [rank,(asc_heads a r).idx m u,slotLt,n,ne_eq,k,false_or,not_false_eq_true,true_and]

theorem Slot.rank_le (p : Slot a r x) (q : Slot a r y) :
    rank a r x ≤ rank a r y ↔ slotLe r x y := by
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h with e|e
    · exact .inl (p.by_rank q e)
    exact .inr ((p.rank_lt q).mp e)
  rintro (rfl|h)
  · exact Nat.le_refl _
  exact Nat.le_of_lt ((p.rank_lt q).mpr h)

theorem partners_cut (a : Graph) (r t : Nat) (h : j ≤ i) :
    (partners a r t i).filter (fun z => z < j) = partners a r t j := by
  rw [partners,partners,List.filter_filter]
  apply List.filter_congr
  intro z _
  by_cases q : z < j
  · simp [q,Nat.lt_of_lt_of_le q h]
  simp [q]

theorem partner_idx (h : x ∈ partners a r t i) :
    (partners a r t i).idxOf x = countAt a r t x := by
  have l := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).1
  rw [(asc_partners _ _ _ _).count h,partners_cut _ _ _ (Nat.le_of_lt l)]
  rfl

end BLBMS
