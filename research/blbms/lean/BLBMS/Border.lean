import BLBMS.BandMap
/-! Stopping at a retained event cannot strand a missing star.
If its old right anchor is outside the cut, the retained event lies
in the block of another request of that same parent. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

theorem Coherent.between (s : Coherent a) (q : IsCol a r) (A : x ∈ heads a r)
    (B : y ∈ heads a r) (C : z ∈ heads a r) (m : x<y) (n : y<z)
    (k : parent a z=parent a x) : parent a y=parent a x := by
  have U := (root_address s.scope (q.head A).bound (q.head A).kind).2
  have V := (root_address s.scope (q.head C).bound (q.head C).kind).2
  rw [k] at V
  have f := s.addr q A B m
  have g := s.addr q B C n
  refine parent_eq ?_ (by omega)
  rw [owner_equal B,←owner_equal A]
  exact (root_address s.scope (q.head A).bound (q.head A).kind).1

def Pinned (a : Graph) (K : Nat → Prop) (n : Nat) :=
  ∀ ⦃x⦄, x<n → ClearAt a x → marked a x → ¬K x →
    ∀ ⦃z⦄, z ∈ heads a (owner a x) → x<z → n≤z →
      ∃ y, y ∈ heads a (owner a x) ∧ x<y ∧ y<n

theorem pinned_of (s : Form a) (w : ClearAt a i) (r : marked a i → K i)
    (p : i<n) (k : n≤past a i) (d : n=i+1 ∨ n=past a i) :
    Pinned a K n := by
  intro x l _ g q z f _ b
  have h := s.star_head (Nat.lt_of_lt_of_le l (Nat.le_trans k (past_le _ _))) g
  have o := h.at_owner s.scope
  have m : x<i := by
    rcases Nat.lt_trichotomy x i with j|e|j
    · exact j
    · exact (q (e.symm ▸ r (e ▸ g))).elim
    have H : Within a i x := ⟨j,Nat.lt_of_lt_of_le l k⟩
    have I := d.resolve_left (by omega)
    have U : Within a i z := by
      rcases H.container o with E|E
      · exact E.symm ▸ head_within f
      exact E.trans (head_within f)
    have := U.2; omega
  have E := (head_within f).right (Nat.lt_trans (head_mem o).1 m) (by omega : i≤z)
  obtain ⟨y,yh,t⟩ := E.child s.scope
  have a : y≤i := t.elim Nat.le_of_eq fun c => Nat.le_of_lt c.1
  refine ⟨y,yh,?_,Nat.lt_of_le_of_lt a p⟩
  apply Nat.lt_of_not_ge; intro H
  rcases Nat.eq_or_lt_of_le H with rfl|v
  · exact w _ (t.resolve_left (Nat.ne_of_lt m)) g
  have := head_disjoint yh o v
  rcases t with rfl|j
  · omega
  have := j.2; omega

theorem pinned (s : Form a) (w : ClearAt a i) (r : K i)
    (p : i<n) (k : n≤past a i) (d : n=i+1 ∨ n=past a i) :
    Pinned a K n := pinned_of s w (fun _ => r) p k d

theorem Band.piece (Q : Band a l K) (f : Same a b b.length) (o : Pinned a K b.length) :
    Band b l (fun x => K x ∧ x<b.length) := by
  have t := f.clip.coherent Q.form
  refine ⟨t,fun _ h => Q.lo h.1,fun _ h => h.2,
    fun _ h => f.clear h.2 (Q.clear h.1),?_⟩
  intro x y b' g v
  refine ⟨Classical.byContradiction fun k => ?_,b'⟩
  have L := f.symm.clear b' g
  obtain ⟨j,h,w,z,_,H,r,e⟩ := Q.missing y (Nat.lt_of_lt_of_le b' f.left) L k
  rcases v with v|v|⟨u,A,R⟩
  · exact v ((f.mark b').mp h)
  · apply v
    unfold Later
    rw [← f.key.own b',←f.key.root b']
    rcases Nat.lt_or_ge z b.length with q|q
    · exact ⟨_,(f.key.mem q).mp H,r,(f.key.root q).symm.trans e⟩
    obtain ⟨Y,h',n,l⟩ := o b' L h k H r q
    exact ⟨_,(f.key.mem l).mp h',n,(f.key.root l).symm.trans
      (Q.form.between (j.ownerCol Q.form.scope) (j.at_owner Q.form.scope)
        h' H n (by omega) e)⟩
  have a := Nat.lt_trans A.2.2.1 b'
  rw [← f.key.own b'] at A
  rw [←f.key.root b',←f.dest b'] at R
  exact w ⟨_,f.key.next b' A,f.symm.ray t.toForm R a⟩

#print axioms Band.piece
end BLBMS
