import BLBMS.Whole
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r l t d e n h x y : Nat} {f : Nat → Nat}

theorem Window.complete (u : Window a b n) (s : Coherent a) (g : Coherent b)
    (H : IsHead a h) (m : past a h ≤ n) (v : past b h ≤ n)
    (edges : ∀ x, x < n → dest a x = dest b x)
    (marks : ∀ x, Within a h x → (marked a x ↔ marked b x))
    (paths : ∀ y t z c, past a y < n → Ray a y t z c → Ray b y t z c) :
    Whole a h b h id := by
  have j := Nat.lt_of_lt_of_le (past_gt H.bound) m
  have L : ∀ ⦃x⦄, Within a h x → x < n := fun _ p => Nat.lt_of_lt_of_le p.2 m
  refine ⟨s,g,H,u.head j H,rfl,fun _ v => (u.within (L v)).mp v,
    fun y q => ⟨_,(u.within (Nat.lt_of_lt_of_le q.2 v)).mpr q,rfl⟩,fun _ _ _ _ t => t,?_,
    fun _ p => u.kind (L p),fun _ p => marks _ p,?_,fun _ p _ => edges _ (L p),?_,?_⟩
  · intro x p; simp only [id,u.depth (L p),u.depth j]
  · intro x p _; rw [edges _ (L p)]; exact Iff.rfl
  · intro x y p q _ _; rw [u.root (L p),u.root (L q)]; exact Iff.rfl
  intro x y p q E w
  obtain ⟨z,c,R,_⟩ := s.next (E.ownerCol s.scope) w
  have J := Nat.lt_of_le_of_lt (head_disjoint w.1 w.2.1 w.2.2.1) (L p)
  refine ⟨z,z,c,R,?_⟩
  rw [id,id,←u.root (L p)]
  exact paths _ _ _ _ J R

theorem Same.whole (u : Same a b n) (s : Coherent a) (g : Coherent b)
    (H : IsHead a h) (m : past a h ≤ n) (v : past b h ≤ n) :
    Whole a h b h id :=
  u.key.complete s g H m v (fun _ => u.dest) (fun _ p => u.mark (Nat.lt_of_lt_of_le p.2 m))
    fun _ _ _ _ j q => u.ray s.toForm q (Nat.lt_trans (past_gt q.source) j)

theorem Same.closed (u : Same a b n) (s : Coherent a) (g : Coherent b)
    (H : IsHead a h) (m : past a h < n) : Whole a h b h id :=
  u.whole s g H (Nat.le_of_lt m) (by rw [←u.key.past_eq m]; omega)

theorem Clip.whole (p : Clip a b) (s : Coherent a) (H : IsHead a h)
    (m : past a h ≤ b.length) (M : ∀ x, Within a h x → marked a x → marked b x) :
    Whole a h b h id := by
  apply p.toWindow.complete s (p.coherent s) H m (past_le _ _) (fun _ E => p.goal E)
    (fun _ v => ⟨M _ v,p.weak (Nat.lt_of_lt_of_le v.2 m)⟩)
  intro y t z c j q
  obtain ⟨d,r,_,w⟩ := p.path s.toForm q (Nat.lt_trans (past_gt q.source) j)
  exact w j ▸ r

theorem Clip.closed (p : Clip a b) (s : Coherent a) (H : IsHead a h)
    (m : past a h < b.length) : Whole a h b h id :=
  p.whole s H (Nat.le_of_lt m) fun _ v =>
    p.back (Nat.lt_trans v.2 m) (Nat.lt_of_le_of_lt v.nested m)

theorem Port.late (q : l ≤ x) : Port a r l x := .inr (.inr (.inr q))

theorem Relocate.le (m : Relocate a b r l t d e f)
    (h : Port a r l x) (k : Port a r l y) : f x ≤ f y ↔ x ≤ y := by
  constructor
  · exact fun u => Nat.le_of_not_lt fun v => Nat.not_le_of_lt (m.strict k h v) u
  intro u
  rcases Nat.eq_or_lt_of_le u with q|q
  · rw [q]; exact Nat.le_refl _
  exact Nat.le_of_lt (m.strict h k q)

theorem Relocate.equal (m : Relocate a b r l t d e f)
    (h : Port a r l x) (k : Port a r l y) : f x = f y ↔ x = y :=
  ⟨fun u => Nat.le_antisymm ((m.le h k).mp (Nat.le_of_eq u))
     ((m.le k h).mp (Nat.le_of_eq u.symm)),congrArg _⟩

theorem Paste.through (p : Paste a b r l t d e f) (q : l < x) (g : IsHead a x) :
    Carried a b r t d x f :=
  (p.carry (Nat.le_of_lt q) g).resolve_right fun m => Nat.ne_of_lt q m.1.symm

theorem Paste.whole (p : Paste a b r l t d e f) (L : l ≤ h) (H : IsHead a h) :
    Whole a h b (f h) f := by
  have S := p.sourceForm
  have J : ∀ ⦃x⦄, Within a h x → l < x := fun _ u => Nat.lt_of_le_of_lt L u.1
  have U : ∀ ⦃x⦄, Within a h x → l ≤ x := fun _ u => Nat.le_of_lt (J u)
  have V : ∀ ⦃x⦄, Within a h x → Port a r l x := fun _ u => .late (U u)
  have K := p.lateEq L
  have P (x) (u : Within a h x) (g : IsHead a x) : parent b (f x) = f (parent a x) := by
    rw [p.lateEq (U u),p.parent (U u) g (p.through (J u) g).addr]
  have E (x) (u : Within a h x) (g : IsHead a x) : f (dest a x) = dest b (f x) := by
    rw [p.lateEq (U u),(p.through (J u) g).fixed]
  refine ⟨p.coherent,p.result,H,K.symm ▸ p.head L H,rfl,?_,?_,
    fun _ _ u v => p.strict (V u) (V v),?_,?_,?_,?_,fun _ => E _,?_,?_⟩
  · intro x u
    rw [K,p.lateEq (U u),Within,p.toMount.past L H.bound]
    exact ⟨Nat.add_lt_add_right u.1 _,Nat.add_lt_add_right u.2 _⟩
  · intro y u
    rw [K,Within,p.toMount.past L H.bound] at u
    refine ⟨y-d,⟨by omega,by omega⟩,?_⟩
    rw [p.lateEq (by omega : l ≤ y-d)]; omega
  · intro x u
    rw [K,p.lateEq (U u),p.depth (U u) u.bound,p.depth L H.bound]
    omega
  · intro x u
    rw [p.lateEq (U u),p.kind (U u) u.bound]
  · intro x u
    rcases vertex u.bound with v|v
    · exact iff_of_false (v.clear S) ((p.lateEq (U u)).symm ▸ (p.col (U u) v).clear p.form)
    rw [marked,marked,p.lateEq (U u),(p.through (J u) v).star]
  · intro x u g
    rw [←E x u g,p.le ((V u).goal p.source S g) (.late L)]
  · intro x y u v g h
    rw [P _ u g,P _ v h,p.equal ((V v).root p.source S h) ((V u).root p.source S g)]
  intro x y u v g h
  obtain ⟨z,c,q,_⟩ := p.coherent.next (g.ownerCol S.scope) h
  exact ⟨_,_,_,q,(P _ u g).symm ▸ p.ray (V v) q⟩

end BLBMS
