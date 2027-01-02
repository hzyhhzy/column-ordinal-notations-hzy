import BLBMS.Safe
namespace BLBMS
set_option autoImplicit false

def OnPorts (a : Graph) (r l : Nat) (f : Nat → Nat) : Rel :=
  fun x y => Port a r l x ∧ f x = y

variable {a b : Graph} {r l t d e x y z h k n : Nat} {f : Nat → Nat}

theorem Relocate.site_head (p : Relocate a b r l t d e f) (s : inScope a)
    (u : Port a r l x) (q : IsHead a x) : BLBMS.owner b (f x) = f (BLBMS.owner a x) := by
  rcases u.head q p.source.col with w|⟨m,_⟩|w
  · rw [p.early w,p.early (Nat.lt_trans (q.attached s).1 w),
      p.old.key.own (Nat.lt_trans w p.source.beginLt)]
  · rw [owner_equal m,p.start,owner_equal (p.root_head m)]
  rw [p.lateEq w,p.owner s w q]

theorem Relocate.movesHead (p : Relocate a b r l t d e f)
    (u : Port a r l x) (q : IsHead a x) : IsHead b (f x) := by
  rcases u.head q p.source.col with w|⟨m,_⟩|w
  · rw [p.early w]; exact p.old.key.head (Nat.lt_trans w p.source.beginLt) q
  · exact p.target.col.head (p.root_head m)
  rw [p.lateEq w]; exact p.head w q

theorem Paste.headAt (p : Paste a b r l t d e f)
    (u : Port a r l x) (q : IsHead a x)
    (v : Port a r l y) (m : y ∈ heads a (owner a x)) : f y ∈ heads b (owner b (f x)) := by
  have s := p.sourceForm.scope
  have j := (q.ownerCol s).head m
  have i := p.movesHead v j
  have w := i.at_owner p.scope
  rw [p.site_head s v j,owner_equal m,←p.site_head s u q] at w
  exact w

theorem Paste.wrap (p : Paste a b r l t d e f)
    (H : IsHead a h) (K : IsHead a k) (u : Port a r l h) (v : Port a r l k)
    (i : Port a r l x) (j : Port a r l y) (w : Wrap a h k x y) :
    Wrap b (f h) (f k) (f x) (f y) := by
  have s := p.sourceForm.scope
  rcases w with ⟨m,rfl⟩|⟨A,U,B,V,R⟩
  · left
    rw [p.site_head s u H]
    exact ⟨p.strict i (u.site p.source s H) m,rfl⟩
  refine .inr ⟨p.headAt u H i A,(p.le i u).mpr U,p.headAt v K j B,(p.le j v).mpr V,?_⟩
  rw [p.site_head s u H]; exact p.ray j R

theorem Paste.isometry (p : Paste a b r l t d e f) (u : l ≤ h) (H : IsHead a h) :
    Iso a h b (f h) (OnPorts a r l f) :=
  (p.whole u H).skeleton.iso fun _ v q _ =>
    ⟨(Port.late (Nat.le_trans u (Nat.le_of_lt (v.region p.sourceForm).1))).goal
      p.source p.sourceForm q,rfl⟩

theorem Paste.earlyIso (p : Paste a b r l t d e f) (m : h < r) (H : IsHead a h)
    (j : past a h ≤ r) : Iso a h b (f h) (OnPorts a r l f) := by
  rw [p.early m]
  apply (p.old.closed p.coherent p.result H (Nat.lt_of_le_of_lt j p.source.beginLt)).skeleton.iso
  intro x _ _ v
  have q := Nat.lt_of_le_of_lt v m
  exact ⟨.inl q,p.early q⟩

theorem Paste.partnerIso (p : Paste a b r l t d e f) (m : h ∈ heads a r) (u : h < l)
    (j : past b h ≤ l) (M : Mirrors b (l+d)) :
    Iso a h b (f h) (OnPorts a r l f) := by
  have C := p.source.col
  have J := p.old.whole p.coherent p.result (C.head m) (p.source.ends m u) j
  obtain ⟨B,F,G⟩ := p.partners m u
  have L : Iso b h b (f h) (Wrap b h (f h)) :=
    M.chain p.form (p.target.col.head B) (p.target.ends B F) G
  apply (J.skeleton.simple.trans L p.form).limit p.sourceForm
  rintro x y k X ⟨z,W,Q⟩
  change x = z at W
  subst z
  have A : owner b h = r := (p.old.key.own u).symm.trans (owner_equal m)
  rw [Wrap,A,owner_equal B] at Q
  rw [owner_equal m] at X
  rcases Q with ⟨D,rfl⟩|⟨D,_,T,_,R⟩
  · exact ⟨.inl D,p.early D⟩
  have E := (p.old.key.mem (Nat.lt_of_le_of_lt k u)).mpr D
  obtain ⟨T',_,R'⟩ := p.partners E (Nat.lt_of_le_of_lt k u)
  exact ⟨.inr (.inr (.inl ⟨E,Nat.lt_of_le_of_lt k u⟩)),
    p.result.partner_unique p.target.col T' T R' R⟩

theorem Paste.donorIso (p : Paste a b r l t d e f)
    (M : Mirrors b (l+d)) (F : ∀ y ∈ heads a r, y < l → past b y ≤ l)
    (K : IsHead a k) (v : l ≤ k) (m : marked a k) :
    Iso a (dest a k) b (f (dest a k)) (OnPorts a r l f) := by
  have s := p.sourceForm
  obtain ⟨H,j⟩ := s.donor K m
  have n : Port a r l k := .late v
  rcases (n.goal p.source s K).head H p.source.col with q|⟨d,u⟩|q
  · exact p.earlyIso q H (p.source.external q (p.source.owner s.scope v K)
      (K.ownerCol s.scope).bound j)
  · exact p.partnerIso d u (F _ d u) M
  exact p.isometry q H

theorem Paste.carriedTwin (p : Paste a b r l t d e f)
    (M : Mirrors b (l+d)) (F : ∀ y ∈ heads a r, y < l → past b y ≤ l)
    (K : IsHead a k) (v : l ≤ k) (m : marked a k) (s : Twin a (dest a k) k) :
    Twin b (f (dest a k)) (f k) := by
  apply s.move p.sourceForm (p.donorIso M F K v m) (p.isometry v K)
  rintro x _ y _ ⟨i,rfl⟩ ⟨j,rfl⟩ w
  exact p.wrap (p.sourceForm.donor K m).1 K ((Port.late v).goal p.source p.sourceForm K) (.late v) i j w

end BLBMS
