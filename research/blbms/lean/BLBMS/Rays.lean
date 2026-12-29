import BLBMS.Links

/-! A ray follows the actual pointers. The bit is true exactly when
every head before the endpoint has a star. The target's bit is not
read, including in the zero-length ray. -/
namespace BLBMS
set_option autoImplicit false

inductive Ray (a : Graph) : Nat → Nat → Nat → Bool → Prop
  | stop {x r} (e : Slot a r x) : Ray a x r x true
  | hop {x r y b} (e : IsHead a x) (p : Ray a (dest a x) r y b) :
      Ray a x r y ((cell a x).star && b)

variable {a : Graph} {x y z w u r t l fuel : Nat} {b c : Bool}

theorem Ray.finish (h : Ray a x r y b) : Slot a r y := by
  induction h with
  | stop p => exact p
  | hop _ _ ih => exact ih

theorem Ray.source (h : Ray a x r y b) : x < a.length := by
  cases h with
  | stop p => exact p.bound
  | hop p _ => exact p.bound

theorem Ray.fromCol (h : Ray a x r y b) (p : IsCol a x) :
    r = x ∧ y = x ∧ b = true := by
  cases h with
  | stop z => exact ⟨z.unique p.slot,rfl,rfl⟩
  | hop e _ => exact (e.not_col p).elim

theorem Ray.thenRay (h : Ray a x r y b) (p : Ray a y t z c) :
    Ray a x t z (b && c) := by
  induction h with
  | stop => exact p
  | hop e _ ih =>
    rw [Bool.and_assoc]
    exact .hop e (ih p)

theorem Ray.strip (h : Ray a x r y b) (n : site a x ≠ r) :
    IsHead a x ∧ ∃ c, Ray a (dest a x) r y c ∧ b = ((cell a x).star && c) := by
  cases h with
  | stop p => exact (n p.site_eq).elim
  | hop p d => exact ⟨p,_,d,rfl⟩

theorem Ray.strong (h : Ray a x r y true) (n : site a x ≠ r) :
    IsHead a x ∧ marked a x ∧ Ray a (dest a x) r y true := by
  obtain ⟨p,c,l,e⟩ := h.strip n
  obtain ⟨f,rfl⟩ := Bool.and_eq_true_iff.mp e.symm
  exact ⟨p,f,l⟩

theorem Ray.hop_star (e : IsHead a x) (q : marked a x) (p : Ray a (dest a x) r y b) :
    Ray a x r y b := by
  simpa [show (cell a x).star = true from q] using Ray.hop e p

theorem Ray.hop_clear (e : IsHead a x) (q : ¬marked a x) (p : Ray a (dest a x) r y b) :
    Ray a x r y false := by
  unfold marked at q
  simpa [q] using Ray.hop e p

variable (s : Form a)
include s

theorem Ray.index (h : Ray a x r y b) : y ≤ x := by
  induction h with
  | stop => exact Nat.le_refl _
  | hop e _ ih => exact Nat.le_trans ih (Nat.le_of_lt (s.dest_lt e))

theorem Ray.origin (h : Ray a x r y b) :
    (site a x = r ∧ x = y ∧ b = true) ∨ r ∈ visible a (site a x) := by
  induction h with
  | stop p => exact .inl ⟨p.site_eq,rfl,rfl⟩
  | hop e _ ih =>
    right
    rw [e.site_eq]
    have u := (root_address s.scope e.bound e.kind).1
    rw [(s.link e).target.site_eq] at ih
    rcases ih with ⟨d,_,_⟩|p
    · exact d ▸ u
    exact visible_trans p u

theorem Ray.local_eq (h : Ray a x r y b) (p : Slot a r x) : x = y ∧ b = true := by
  rcases h.origin s with e|e
  · exact e.2
  rw [p.site_eq] at e
  exact (Nat.lt_irrefl _ (visible_mem.mp e).1).elim

theorem Ray.unique (h : Ray a x r y b) (v : Ray a x r z c) : y = z ∧ b = c := by
  induction h generalizing z c with
  | stop p =>
    have m := v.local_eq s p
    exact ⟨m.1,m.2.symm⟩
  | @hop x r y b e m ih =>
    have n : site a x ≠ r := by
      have t := (Ray.hop e m).origin s
      rcases t with ⟨_,l,_⟩|p
      · have := m.index s
        have := s.dest_lt e
        omega
      exact (Nat.ne_of_lt (visible_mem.mp p).1).symm
    obtain ⟨_,d,q,rfl⟩ := v.strip n
    obtain ⟨rfl,rfl⟩ := ih q
    exact ⟨rfl,rfl⟩

theorem Ray.targetHead (h : Ray a x r y true) (e : IsHead a x) : IsHead a y := by
  generalize eq : true = b at h
  induction h with
  | stop => exact e
  | hop p _ ih =>
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp eq.symm
    exact ih (s.donor p f).1 g.symm

theorem Ray.direct (e : IsHead a x) :
    Ray a x (parent a x) (dest a x) (cell a x).star := by
  simpa using Ray.hop e (Ray.stop (s.link e).target)

theorem Ray.marked_before {x : Nat} (h : Ray a x r y true) (e : IsHead a x) (n : owner a x ≠ r) :
    past a y ≤ owner a x := by
  obtain ⟨_,q,l⟩ := h.strong (fun j => n (e.site_eq.symm.trans j))
  have k := (s.donor e q).2
  have p := s.dest_lt e
  rcases Nat.eq_or_lt_of_le (l.index s) with rfl|t
  · exact k
  have u := (s.donor e q).1
  have ne : owner a (dest a x) ≠ r := by
    intro j
    have v := u.slot s.scope
    rw [j] at v
    exact Nat.ne_of_lt t (l.local_eq s v).1.symm
  exact Nat.le_trans (Ray.marked_before l u ne)
    (Nat.le_trans (owner_le _ _) (Nat.le_of_lt (s.link e).pastTarget))
termination_by x

theorem allStar_iff (h : IsHead a x) (l : x < fuel) :
    allStar a r fuel x ↔ ∃ y, Ray a x r y true := by
  induction fuel generalizing x with
  | zero => omega
  | succ n ih =>
    simp only [allStar,h.kind,Bool.not_false,Bool.true_and,Bool.or_eq_true,
      beq_iff_eq,Bool.and_eq_true_iff]
    by_cases e : owner a x = r
    · subst r
      exact iff_of_true (.inl rfl) ⟨_,Ray.stop (h.slot s.scope)⟩
    rw [or_iff_right e]
    constructor
    · rintro ⟨m,t⟩
      obtain ⟨y,p⟩ := (ih (s.donor h m).1 (Nat.lt_of_lt_of_le (s.dest_lt h) (by omega))).mp t
      exact ⟨_,Ray.hop_star h m p⟩
    rintro ⟨y,p⟩
    obtain ⟨_,m,t⟩ := p.strong (fun j => e (h.site_eq.symm.trans j))
    exact ⟨m,(ih (s.donor h m).1 (Nat.lt_of_lt_of_le (s.dest_lt h) (by omega))).mpr ⟨y,t⟩⟩

end BLBMS
