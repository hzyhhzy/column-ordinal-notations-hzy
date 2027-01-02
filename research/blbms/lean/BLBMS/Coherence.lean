import BLBMS.Rays

/-! Adjacent fixed references imply monotonicity along any older column.
No alignedness or termination hypothesis occurs in this part. -/
namespace BLBMS
set_option autoImplicit false

def NextHead (a : Graph) (t x y : Nat) :=
  x ∈ heads a t ∧ y ∈ heads a t ∧ x < y ∧
    ∀ z ∈ heads a t, x < z → y ≤ z

def Seam (a : Graph) (x y : Nat) :=
  ∃ z b, Ray a x (parent a y) z b ∧
    (if b then slotLt (parent a y) z (dest a y) else z = dest a y)

structure Coherent (a : Graph) extends Form a where
  next : ∀ ⦃t x y⦄, IsCol a t → NextHead a t x y → Seam a x y

def OrderedEnd (r u v : Nat) (b : Bool) :=
  slotLe r u v ∧ (b = true → slotLt r u v)

variable {a : Graph} {t x y r u v z w : Nat} {b c : Bool}

theorem OrderedEnd.strict (h : slotLt r u v) : OrderedEnd r u v b :=
  ⟨.inr h,fun _ => h⟩

theorem OrderedEnd.trans (h : OrderedEnd r u v b) (p : OrderedEnd r v z c) :
    OrderedEnd r u z b :=
  ⟨h.1.trans p.1, fun l => (h.2 l).trans_le p.1⟩

theorem last_below (P : Nat → Prop) {n i : Nat} (h : P i) (l : i < n) :
    ∃ j, i ≤ j ∧ j < n ∧ P j ∧ ∀ k, P k → j < k → n ≤ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases p : P n
    · exact ⟨n,by omega,by omega,p,fun _ _ m => m⟩
    have ni : i ≠ n := fun eq => p (eq ▸ h)
    obtain ⟨j,d,e,f,g⟩ := ih (by omega)
    refine ⟨j,d,by omega,f,?_⟩
    intro k m o
    have := g k m o
    have : k ≠ n := fun eq => p (eq ▸ m)
    omega

theorem next_before (p : x ∈ heads a t) (q : y ∈ heads a t) (l : x < y) :
    ∃ j, x ≤ j ∧ NextHead a t j y := by
  obtain ⟨j,b,e,f,g⟩ := last_below (fun z => z ∈ heads a t) p l
  exact ⟨j,b,f,q,e,g⟩

theorem Ray.below_parent (s : Form a) (p : IsHead a x) (q : Ray a (dest a x) r z b) :
    parent a x = r ∨ r ∈ visible a (parent a x) := by
  have v := q.origin s
  rw [(s.link p).target.site_eq] at v
  exact v.imp_left And.left

theorem Coherent.previous (s : Coherent a) {y t r v : Nat} {b : Bool}
    (q : Ray a y r v b) (d : IsCol a t) (m : y ∈ heads a t)
    {x : Nat} (l : x ∈ heads a t) (e : x < y) :
    ∃ u c, Ray a x r u c ∧ OrderedEnd r u v c := by
  have h := d.head m
  obtain ⟨j,f,n⟩ := next_before l m e
  have jj := n.1
  have jy := n.2.2.1
  have K : ∃ w b, Ray a j r w b ∧ OrderedEnd r w v b := by
    by_cases E : t = r
    · subst t
      obtain ⟨rfl,rfl⟩ := q.local_eq s.toForm ⟨d,.inr m⟩
      exact ⟨j,true,.stop ⟨d,.inr jj⟩,.strict
        ⟨(Nat.ne_of_lt (head_mem jj).1).symm,.inr jy⟩⟩
    obtain ⟨_,c,k,_⟩ := q.strip (fun g => E ((Slot.site_eq ⟨d,.inr m⟩).symm.trans g))
    obtain ⟨z,i,o,p⟩ := s.next d n
    cases i with
    | false =>
      simp only [Bool.false_eq_true, if_false] at p
      subst z
      exact ⟨v,false,o.thenRay k,.refl _ _,fun l => by contradiction⟩
    | true =>
      change slotLt (parent a y) z (dest a y) at p
      have A := (s.link h).target
      rcases A.position with u|u
      · have I := k.fromCol (show IsCol a (dest a y) from u.symm ▸ A.col)
        have J := I.1.trans u
        subst r
        rw [I.2.1]
        exact ⟨_,_,o,.strict p⟩
      have v1 := o.finish.mem p.1
      have v2 := o.finish.before A p (A.col.head u)
      have small := s.dest_lt h
      obtain ⟨w,g,m',j'⟩ := s.previous k A.col u v1 v2
      exact ⟨w,g,o.thenRay m',j'⟩
  rcases Nat.eq_or_lt_of_le f with rfl|g
  · exact K
  obtain ⟨w,b,i,o⟩ := K
  obtain ⟨u,c,p,z⟩ := s.previous i d jj l g
  exact ⟨u,c,p,z.trans o⟩
termination_by y

theorem Coherent.earlier (s : Coherent a) (p : Slot a t x) (q : Slot a t y)
    (e : slotLt t x y) (h : Ray a y r v b) :
    ∃ u c, Ray a x r u c ∧ OrderedEnd r u v c := by
  rcases q.position with rfl|f
  · obtain ⟨rfl,rfl,rfl⟩ := h.fromCol q.col
    exact ⟨_,_,.stop p,.strict e⟩
  exact s.previous h q.col f (p.mem e.1) (p.before q e (q.col.head f))

theorem Coherent.monotone (s : Coherent a) (p : Slot a t x) (q : Slot a t y)
    (e : slotLt t x y) (h : Ray a x r u c) (k : Ray a y r v b) :
    OrderedEnd r u v c := by
  obtain ⟨_,_,h',f⟩ := s.earlier p q e k
  obtain ⟨rfl,rfl⟩ := h.unique s.toForm h'
  exact f

theorem Coherent.addr (s : Coherent a) (h : IsCol a t)
    (p : x ∈ heads a t) (q : y ∈ heads a t) (k : x < y) :
    (cell a y).addr ≤ (cell a x).addr := by
  have X := h.head p
  have Y := h.head q
  obtain ⟨u,c,r,_⟩ := s.previous (Ray.direct s.toForm Y) h q p k
  have v := Y.parent_lt s.scope
  rw [owner_equal q] at v
  obtain ⟨_,b,g,_⟩ := r.strip (by rw [X.site_eq,owner_equal p]; omega)
  rw [← (root_address s.scope X.bound X.kind).2,← (root_address s.scope Y.bound Y.kind).2]
  rcases g.below_parent s.toForm X with d|d
  · rw [d]; exact Nat.le_refl _
  exact Nat.le_of_lt (visible_lt d)

end BLBMS
