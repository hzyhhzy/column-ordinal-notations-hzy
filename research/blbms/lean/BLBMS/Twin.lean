import BLBMS.Sparse
/-! The external interface of two equivalent heights. At the root
column, touched heads correspond by all-star paths. Earlier fixed
targets are shared literally. -/
namespace BLBMS
set_option autoImplicit false

def Wrap (a : Graph) (h k : Nat) : Rel := fun x y =>
  (x < owner a h ∧ x = y) ∨ (x ∈ heads a (owner a h) ∧ x ≤ h ∧
    y ∈ heads a (owner a k) ∧ y ≤ k ∧ Ray a y (owner a h) x true)

def Twin (a : Graph) (h k : Nat) : Prop := Iso a h a k (Wrap a h k)

def Mirrors (a : Graph) (n : Nat) := ∀ ⦃x⦄, IsHead a x → past a x ≤ n → marked a x →
    Twin a (dest a x) x

structure Sound (a : Graph) : Prop extends Coherent a where
  mirrors : Mirrors a a.length

variable {a b : Graph} {h k x y z u v t n j : Nat} {P : Nat → Prop}
  {R S : Rel} {f : Nat → Nat}

theorem Sound.twin (s : Sound a) (H : IsHead a h) (m : marked a h) : Twin a (dest a h) h :=
  s.mirrors H (past_le _ _) m

theorem Coherent.partner_unique (s : Coherent a) (T : IsCol a t)
    (X : x ∈ heads a t) (Y : y ∈ heads a t)
    (p : Ray a x u z true) (q : Ray a y u z true) : x = y := by
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact (slotLt.irrefl _ _ ((s.prior_iff T X Y p q).mp l)).elim
  · exact l
  exact (slotLt.irrefl _ _ ((s.prior_iff T Y X q p).mp l)).elim

theorem Wrap.join (p : Wrap a h j x y) (q : Wrap a j k y z)
    (l : owner a h ≤ owner a j) : Wrap a h k x z := by
  rcases p with ⟨u,rfl⟩|⟨A,U,B,V,R⟩ <;> rcases q with ⟨d,rfl⟩|⟨C,W,D,T,S⟩
  · exact .inl ⟨u,rfl⟩
  · have := (head_mem C).1; omega
  · have := (head_mem B).1; omega
  exact .inr ⟨A,U,D,T,S.thenRay R⟩

theorem Twin.trans (p : Twin a h j) (q : Twin a j k)
    (s : Form a) (l : owner a h ≤ owner a j) : Twin a h k := by
  exact (Iso.trans p q s).imp fun _ _ ⟨_,m,n⟩ => m.join n l

theorem Iso.limit (p : Iso a h b k R) (s : Form a)
    (q : ∀ x y, x ≤ h → (x < owner a h ∨ x ∈ heads a (owner a h)) → R x y → S x y) :
    Iso a h b k S := by
  obtain ⟨f,m⟩ := p
  exact ⟨f,{m with outer := fun _ u e l => q _ _ l
                                         (inner_slot s m.left (u.region s) e l) (m.outer u e l)}⟩

theorem Twin.refl (s : Form a) (H : IsHead a h) : Twin a h h := by
  apply (Iso.refl H).limit s
  rintro x _ l (u|u) rfl
  · exact .inl ⟨u,rfl⟩
  exact .inr ⟨u,l,u,l,.stop ⟨H.ownerCol s.scope,.inr u⟩⟩

theorem Mirrors.down (m : Mirrors a n) (l : t ≤ n) : Mirrors a t :=
  fun _ e p => m e (Nat.le_trans p l)

theorem Mirrors.chain (m : Mirrors a n) (s : Form a) (H : IsHead a h) (L : past a h ≤ n)
    (R : Ray a h t k true) : Twin a k h := by
  induction h using Nat.strongRecOn generalizing t k with
  | ind h ih =>
    by_cases u : site a h = t
    · have v := H.slot s.scope
      rw [←H.site_eq,u] at v
      rw [←(R.local_eq s v).1]; exact Twin.refl s H
    obtain ⟨_,g,r⟩ := R.strong u
    obtain ⟨D,p⟩ := s.donor H g
    have q := ih _ (s.dest_lt H) D (Nat.le_trans p
      (Nat.le_trans (owner_le _ _) (Nat.le_trans (Nat.le_of_lt (past_gt H.bound)) L))) r
    apply q.trans (m H L g) s
    rw [r.finish.actual (r.targetHead s D)]
    rcases r.origin s with w|w
    · rw [←w.1,D.site_eq]; exact Nat.le_refl _
    rw [D.site_eq] at w; exact Nat.le_of_lt (visible_mem.mp w).1

theorem Sound.chain (s : Sound a) (H : IsHead a h) (R : Ray a h t k true) :
    Twin a k h := s.mirrors.chain s.toForm H (past_le _ _) R

theorem Twin.move (p : Twin a h k) (s : Form a)
    (q : Iso a h b x R) (v : Iso a k b y S)
    (e : ∀ u u' w w', R u u' → S w w' → Wrap a h k u w → Wrap b x y u' w') :
    Twin b x y := by
  apply (((q.symm s).trans p s).trans v s).imp
  rintro _ _ ⟨_,⟨_,r,t⟩,g⟩
  exact e _ _ _ _ r g t

theorem Widen.twin (p : Widen a b x y) (H : IsHead a h) (K : IsHead a k) (v : Twin a h k) :
    Twin b (leap x y h) (leap x y k) := by
  apply v.move p.form (p.skeleton H).simple (p.skeleton K).simple
  intro i i' j j' l m R
  unfold IsMap at l m
  subst i'; subst j'
  rw [Wrap,p.owner H.bound H.pos,p.owner K.bound K.pos,leap_lt,leap_eq,leap_le,leap_le]
  rcases R with w|⟨u,g,t,d,q⟩
  · exact .inl w
  exact .inr ⟨(p.mem (head_within u).bound (H.ownerCol p.form.scope).bound).mpr u,g,
    (p.mem (head_within t).bound (K.ownerCol p.form.scope).bound).mpr t,d,p.ray q⟩

end BLBMS
