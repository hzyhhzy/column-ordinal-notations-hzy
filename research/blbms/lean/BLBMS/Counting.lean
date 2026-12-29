import BLBMS.Slots
/-! The matched partners of an unprocessed head already enumerate
an actual initial segment of the root. The proof is by bounded rank
counting, so it also treats a reference to the column end. -/
namespace BLBMS
set_option autoImplicit false

def Counted (a : Graph) (t i : Nat) :=
  ∀ ⦃r z b⦄, Ray a i r z b → countAt a r t i = rank a r z

def Processed (a : Graph) (i : Nat) :=
  ∀ ⦃t x⦄, IsCol a t → x ∈ heads a t → x < i → Counted a t x

variable {a : Graph} {t i x r z v k j d u : Nat} {b : Bool}

theorem Processed.mono (h : Processed a i) (l : j ≤ i) : Processed a j :=
  fun _ _ p q e => h p q (Nat.lt_of_lt_of_le e l)

theorem partner_spec (s : Form a) (p : IsCol a t) :
    x ∈ partners a r t i ↔ x ∈ heads a t ∧ x < i ∧ ∃ z, Ray a x r z true := by
  simp only [partners,List.mem_filter,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact and_congr_right fun l => and_congr_right fun _ =>
    allStar_iff s (p.head l) (p.head l).bound

theorem count_self (s : Form a) (p : IsCol a t) (q : i ∈ heads a t) :
    countAt a t t i = rank a t i := by
  rw [rank,(asc_heads _ _).count q,countAt]
  congr 1
  apply Asc.congr (asc_partners _ _ _ _) (List.Pairwise.filter _ (asc_heads _ _))
  intro j
  rw [partner_spec s p,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,_,.stop ⟨p,.inr e.1⟩⟩⟩

theorem partner_le (s : Form a) (p : Processed a i)
    (h : IsCol a t) (e : x ∈ heads a t) (l : x < i)
    (q : Ray a x r z true) : rank a r z < countAt a r t i := by
  have w := (partner_spec s h).mpr ⟨e,l,_,q⟩
  rw [← p h e l q,← partner_idx w]
  exact List.idxOf_lt_length_of_mem w

theorem Processed.entry (p : Processed a i) (s : Form a) (h : IsCol a t)
    (l : k < countAt a r t i) :
    ∃ x, x ∈ heads a t ∧ x < i ∧ (partners a r t i)[k]? = some x ∧
      ∃ z, Ray a x r z true ∧ rank a r z = k := by
  change k < (partners a r t i).length at l
  have m := List.getElem_mem (l := partners a r t i) l
  obtain ⟨e,u,z,q⟩ := (partner_spec s h).mp m
  refine ⟨_,e,u,List.getElem?_eq_getElem l,z,q,?_⟩
  rw [← p h e u q,← partner_idx m]
  exact (asc_partners _ _ _ _).nodup.idxOf_getElem _ _

theorem Processed.bridge (p : Processed a i) (s : Form a) (h : IsCol a t)
    (v : Slot a r z) (l : rank a r z < countAt a r t i) :
    let x := matchAt a r t i z
    x ∈ heads a t ∧ x < i ∧ Ray a x r z true := by
  obtain ⟨x,e,u,w,g,q,b⟩ := p.entry s h l
  have f := q.finish.by_rank v b
  have o : matchAt a r t i z = x := by
    change (partners a r t i)[rank a r z]?.getD 0 = x
    rw [w]; rfl
  rw [o]
  subst g
  exact ⟨e,u,q⟩

theorem Processed.no_overrun (p : Processed a i) (s : Coherent a)
    (h : IsCol a t) (e : i ∈ heads a t) (q : Ray a i r z b) :
    countAt a r t i ≤ rank a r z := by
  apply Nat.le_of_not_lt
  intro l
  obtain ⟨m,_,_,g,w,u,v⟩ := p.entry s.toForm h l
  have K := (partner_spec s.toForm h).mp (List.mem_of_getElem? g)
  have j := (s.monotone ⟨h,.inr K.1⟩ ⟨h,.inr e⟩
    ⟨(Nat.ne_of_lt (head_mem K.1).1).symm,.inr K.2.1⟩ u q).2 rfl
  have := (u.finish.rank_lt q.finish).mpr j
  omega

theorem Processed.across (p : Processed a i) (s : Coherent a)
    (h : IsCol a t) (e : i ∈ heads a t) (l : IsHead a i)
    (f : countAt a (parent a i) t i = rank a (parent a i) (dest a i))
    (q : Ray a (dest a i) r z b) : countAt a r t i = rank a r z := by
  apply Nat.le_antisymm (p.no_overrun s h e (Ray.hop l q))
  have D := (s.link l).target
  rcases D.position with g|m
  · have u := q.fromCol (show IsCol a (dest a i) from g.symm ▸ D.col)
    rw [u.1,u.2.1,g]
    simpa [g] using Nat.le_of_eq f.symm
  have sm := s.dest_lt l
  have v := p D.col m sm q
  apply Nat.le_of_not_lt
  intro c
  have n : countAt a r t i < countAt a r (parent a i) (dest a i) := by omega
  obtain ⟨w,y,U,_,d,C,B⟩ := (p.mono (Nat.le_of_lt sm)).entry s.toForm D.col n
  have W : Slot a (parent a i) w := ⟨D.col,.inr y⟩
  have Q : rank a (parent a i) w < countAt a (parent a i) t i := by
    rw [f]
    exact (W.rank_lt D).mpr ⟨(Nat.ne_of_lt (head_mem y).1).symm,.inr U⟩
  obtain ⟨e',l',q'⟩ := p.bridge s.toForm h W Q
  have := partner_le s.toForm p h e' l' (q'.thenRay C)
  omega

theorem Processed.here (p : Processed a i) (s : Coherent a)
    (h : IsCol a t) (e : i ∈ heads a t)
    (f : countAt a (parent a i) t i = rank a (parent a i) (dest a i)) :
    Counted a t i := by
  intro r z b q
  by_cases E : t = r
  · subst r
    obtain ⟨rfl,_⟩ := q.local_eq s.toForm ⟨h,.inr e⟩
    exact count_self s.toForm h e
  obtain ⟨m,_,u,_⟩ := q.strip (fun d => E ((Slot.site_eq ⟨h,.inr e⟩).symm.trans d))
  exact p.across s h e m f u

theorem Counted.direct (s : Form a) (p : Counted a t i) (h : IsHead a i) :
    countAt a (parent a i) t i = rank a (parent a i) (dest a i) :=
  p (Ray.direct s h)

end BLBMS
