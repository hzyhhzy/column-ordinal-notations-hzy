import BLBMS.Unroll

/-! The first unsatisfied request. Its donor is a whole earlier
block and the actual matchAt table gives all the required bridges. -/
namespace BLBMS
set_option autoImplicit false

structure Need (a : Graph) (i : Nat) : Prop extends Coherent a where
  head : IsHead a i
  prior : Processed a i
  diff : disagrees a i

variable {a b : Graph} {i j x y k r t z : Nat}

theorem Coherent.need (s : Coherent a) (m : mismatch a = some i) : Need a i := by
  obtain ⟨v,p,h⟩ := mismatch_spec.mp m
  exact ⟨s,disagree_head p v,processed_of_agree s i h,v⟩

theorem count_mono (a : Graph) (r t : Nat) (h : j ≤ i) : countAt a r t j ≤ countAt a r t i := by
  rw [countAt,countAt,← partners_cut _ _ _ h]
  exact List.length_filter_le _ _

theorem Need.cursor (p : Need a i) : Cursor a i (scan a i) :=
  p.prior.cursor p.toCoherent p.head

theorem Need.mask (p : Need a i) : scan (masked a i) i = scan a i :=
  (masked_eq p.head.bound).scanned p.toForm p.head p.cursor

theorem Need.earlier (p : Need a i) : slotLt (parent a i) (scan a i) (dest a i) := by
  have h := (disagree_iff p.head).mp p.diff
  rw [p.mask] at h
  exact p.cursor.2.1.resolve_left h

theorem Need.mem (p : Need a i) : scan a i ∈ heads a (parent a i) :=
  p.cursor.1.mem p.earlier.1

theorem Need.donor_head (p : Need a i) : IsHead a (scan a i) :=
  p.cursor.1.head p.earlier.1

theorem Need.frozen (p : Need a i) : past a (scan a i) ≤ owner a i :=
  p.toForm.past_earlier p.head p.cursor.1 p.earlier

theorem Need.before (p : Need a i) : scan a i < owner a i :=
  p.cursor.lt p.toForm p.head

theorem Need.lt (p : Need a i) : scan a i < i :=
  Nat.lt_trans p.before (p.head.attached p.scope).1

theorem Need.width_pos (p : Need a i) : 0 < (fillData a i).width :=
  Nat.sub_pos_of_lt (past_gt p.donor_head.bound)

theorem Need.bridge (p : Need a i) (h : x ∈ heads a (parent a i)) (k : x < scan a i) :
    let y := matchAt a (parent a i) (owner a i) i x
    y ∈ heads a (owner a i) ∧ y < i ∧ Ray a y (parent a i) x true := by
  have v : Slot a (parent a i) x := ⟨p.cursor.1.col,.inr h⟩
  apply p.prior.bridge p.toForm (p.head.ownerCol p.scope) v
  rw [← p.cursor.2.2]
  exact (v.rank_lt p.cursor.1).mpr ⟨(Nat.ne_of_lt (head_mem h).1).symm,.inr k⟩

theorem Need.toward (p : Need a i) (h : NextHead a (owner a i) x i) :
    ∃ z, Ray a x (parent a i) z true ∧ slotLt (parent a i) z (scan a i) := by
  have K := p.head.ownerCol p.scope
  obtain ⟨z,b,g,u⟩ := p.next K h
  cases b
  · change z = dest a i at u
    subst z
    have w := p.prior K h.1 h.2.2.1 g
    have N := count_mono a (parent a i) (owner a i) (Nat.le_of_lt h.2.2.1)
    have v := (p.cursor.1.rank_lt (p.link p.head).target).mpr p.earlier
    rw [p.cursor.2.2] at v
    omega
  refine ⟨_,g,(g.finish.rank_lt p.cursor.1).mp ?_⟩
  rw [p.cursor.2.2]
  exact partner_le p.toForm p.prior K h.1 h.2.2.1 g

theorem Need.same (p : Need a i) : Same a (request a i).a (i+1) := by
  change Same a (a.take (i+1)) (i+1)
  exact (prefix_same p.head.bound).symm

theorem Need.same_d (p : Need a i) : (request a i).d = scan a i := by
  dsimp only [request]
  rw [List.take_take,Nat.min_eq_left (Nat.le_succ _),take_cell a (Nat.lt_succ_self i)]
  exact p.mask

theorem Need.same_t (p : Need a i) : (request a i).t = owner a i :=
  (p.same.key.own (Nat.lt_succ_self _)).symm

theorem Need.same_r (p : Need a i) : (request a i).r = parent a i :=
  (p.same.key.root (Nat.lt_succ_self _)).symm

theorem Need.same_past (p : Need a i) :
    past (request a i).a (request a i).d = past a (scan a i) := by
  rw [p.same_d]
  exact (p.same.key.past_eq (Nat.lt_of_le_of_lt p.frozen
    (Nat.lt_succ_of_lt (p.head.attached p.scope).1))).symm

theorem Need.allowed (p : Need a i) : (request a i).allowed := by
  have h : (request a i).i = i := rfl
  dsimp only [Fill.allowed]
  rw [h,request_goal p.head.bound,p.same_t,p.same_r,p.same_past,p.same_d]
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨p.earlier.1,p.earlier.2⟩,p.frozen⟩

theorem Need.matches (p : Need a i) :
    partners (request a i).a (parent a i) (owner a i) i =
      partners a (parent a i) (owner a i) i := by
  have H := p.same
  have V : ReadAt a (request a i).a i := ⟨H.key,fun _ h => H.eq (Nat.lt_succ_of_lt h)⟩
  exact (V.matches p.toForm (p.head.ownerCol p.scope)).symm

theorem Need.shift (p : Need a i) : (request a i).shift = (fillData a i).shift := by
  funext x
  have k : (request a i).i = i := rfl
  dsimp only [Fill.shift]
  rw [k,p.same_d,p.same_t,p.same_r]
  change _ = (if x < parent a i then x else if x == parent a i then owner a i else
    if scan a i ≤ x then i+(x-scan a i) else matchAt a (parent a i) (owner a i) i x)
  -- Only the values on heads strictly before the donor are determined
  -- by the truncated list. Out-of-domain idxOf can vary, but both lookups
  -- are already past the partner list.
  dsimp only [matchAt]
  rw [p.matches]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rename_i w
  have H := p.same.key
  have V := p.lt
  have W : x < i+1 := by omega
  by_cases E : x ∈ heads a (parent a i)
  · rw [show (heads (request a i).a (parent a i)).idxOf x =
      (heads a (parent a i)).idxOf x from (H.rank_head W E).symm]
  have U : x ∉ heads (request a i).a (parent a i) := fun h => E ((H.mem W).mpr h)
  have N := p.cursor.2.2
  have C := rank_lt p.mem
  have D := H.rank_head (Nat.lt_succ_of_lt V) p.mem
  have T := rank_lt ((H.mem (Nat.lt_succ_of_lt V)).mp p.mem)
  unfold countAt at N
  rw [List.idxOf_eq_length E,List.idxOf_eq_length U,
    List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end BLBMS
