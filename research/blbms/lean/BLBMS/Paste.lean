import BLBMS.Carry
/-! A single theorem for the copy in an ordinary expansion, each
special copy and the body of a fresh completion star. Only the first
head may receive a new link. Its ray, not its first edge, is preserved. -/
namespace BLBMS
set_option autoImplicit false

def Previous (a : Graph) (t x : Nat) :=
  x ∈ heads a t ∧ ∀ y ∈ heads a t, y ≤ x

structure Paste (a b : Graph) (r l t d e : Nat) (f : Nat → Nat) : Prop
    extends Transport a b r l t d e f where
  coherent : Coherent a
  baseOK : Coherent (b.take (l+d))
  plain : ∀ ⦃x⦄, l ≤ x → IsCol a x → cell b (x+d) = BLBMS.col (cell b (x+d)).depth
  carry : ∀ ⦃x⦄, l ≤ x → IsHead a x → Carried a b r t d x f ∨
    (x = l ∧ Allowed b (x+d) ∧ Link b (x+d) ∧
      Ray b (x+d) (f (parent a x)) (f (dest a x)) (cell a x).star)
  joint : ∀ ⦃x⦄, x < l+d → NextHead b t x (l+d) → Seam b x (l+d)

variable {a b : Graph} {r l t d e u v x y z i j n : Nat} {f : Nat → Nat} {w : Bool}

theorem prefix_same (p : n ≤ a.length) : Same (a.take n) a n := by
  have q := (Same.cut a n).symm
  rwa [List.length_take,Nat.min_eq_left p] at q

theorem Paste.cut (p : Paste a b r l t d e f) : Same (b.take (l+d)) b (l+d) :=
  prefix_same p.target.stop

theorem Paste.scope (p : Paste a b r l t d e f) : inScope b := by
  apply scope_of
  intro i h
  rcases Nat.lt_or_ge i (l+d) with q|q
  · exact p.cut.key.scope p.baseOK.scope q
  obtain ⟨x,m,k,rfl⟩ := p.late q h
  have L := (p.cut.key.scope p.baseOK.scope p.target.beginLt).1
  refine ⟨p.layer p.coherent.scope L m k,?_⟩
  rcases vertex k with v|v
  · exact .inl (p.col m v).kind
  exact (p.carry m v).elim (fun w => p.allowed m v w.addr) fun w => w.2.1

theorem Paste.form (p : Paste a b r l t d e f) : Form b := by
  refine ⟨p.scope,?_,?_⟩
  · intro i h
    rcases Nat.lt_or_ge i (l+d) with q|q
    · rw [← p.cut.eq q]; exact p.baseOK.plain (p.cut.symm.key.col q h)
    obtain ⟨x,m,k,rfl⟩ := p.late q h.bound
    exact p.plain m ⟨k,(p.kind m k).symm.trans h.kind⟩
  intro i h
  rcases Nat.lt_or_ge i (l+d) with q|q
  · exact p.cut.link p.baseOK.toForm q (p.cut.symm.key.head q h)
  obtain ⟨x,m,k,rfl⟩ := p.late q h.bound
  have u : IsHead a x := ⟨k,(p.kind m k).symm.trans h.kind⟩
  exact (p.carry m u).elim (p.link m u) fun w => w.2.2.1

theorem Paste.edge (p : Paste a b r l t d e f) (v : Port a r l x) (h : IsHead a x) :
    Ray b (f x) (f (BLBMS.parent a x)) (f (dest a x)) (cell a x).star := by
  have s := p.sourceForm
  have K := p.source
  rcases v.head h K.col with m|⟨m,n⟩|m
  · have k := (Nat.lt_trans (h.parent_lt s.scope) (h.attached s.scope).1)
    rw [p.early m,p.early (Nat.lt_trans k m),p.early (Nat.lt_trans (s.dest_lt h) m)]
    exact p.old.ray s (Ray.direct s h) (Nat.lt_trans m K.beginLt)
  · have g := p.old.ray s (Ray.direct s h) n
    have B := (p.partners m n).2.2
    have a := h.parent_lt s.scope
    have c := (s.link h).pastTarget
    rw [owner_equal m] at a c
    rw [p.early a,p.early c]
    exact B.thenRay g
  rw [p.lateEq m]
  rcases p.carry m h with y|y
  · have q := Ray.direct p.form (p.head m h)
    rwa [p.parent m h y.addr,y.fixed,y.star] at q
  exact y.2.2.2

theorem Paste.ray (p : Paste a b r l t d e f) (v : Port a r l x) (h : Ray a x u y w) :
    Ray b (f x) (f u) (f y) w := by
  induction h with
  | stop s => exact .stop (p.slot s (v.position p.source p.sourceForm.scope s))
  | hop q _ ih => exact (p.edge v q).thenRay (ih (v.goal p.source p.sourceForm q))

theorem Ray.port (p : Opening a r l) (s : Form a) (h : Ray a x u y w) (v : Port a r l x) :
    Port a r l y := by
  induction h with
  | stop => exact v
  | hop e _ ih => exact ih (v.goal p s e)

theorem Paste.seam (p : Paste a b r l t d e f) (v : l ≤ x)
    (k : x < y) (m : IsHead a y) (q : Seam a x y) : Seam b (x+d) (y+d) := by
  have X : Port a r l x := .inr (.inr (.inr v))
  have l' := Nat.le_trans v (Nat.le_of_lt k)
  have Y : Port a r l y := .inr (.inr (.inr l'))
  have s := p.sourceForm
  obtain ⟨z,w,h,E⟩ := q
  have u := (p.carry l' m).resolve_right (fun j => by have := j.1; omega)
  have g := p.ray X h
  rw [p.lateEq v] at g
  unfold Seam
  rw [p.parent l' m u.addr,u.fixed]
  refine ⟨_,_,g,?_⟩
  cases w
  · exact congrArg f (show z = dest a y from E)
  exact p.lt_slot (Y.root p.source s m) (h.port p.source s X)
    (Y.goal p.source s m) h.finish E

theorem Same.previous (m : Same a b n) (l : y < n)
    (p : NextHead b t x y) : NextHead a t x y := by
  obtain ⟨u,v,h,w⟩ := p
  refine ⟨(m.key.mem (Nat.lt_trans h l)).mpr u,(m.key.mem l).mpr v,h,?_⟩
  intro z k g
  rcases Nat.lt_or_ge z y with q|q
  · exact w _ ((m.key.mem (Nat.lt_trans q l)).mp k) g
  exact q

theorem Paste.inner (p : Paste a b r l t d e f) (l' : l ≤ x)
    (k : x+d < y+d) (q : IsCol b u) (h : NextHead b u (x+d) (y+d))
    (a' : x < a.length) (b' : y < a.length) : Seam b (x+d) (y+d) := by
  have m : IsHead a x := ⟨a',(p.kind l' a').symm.trans (q.head h.1).kind⟩
  have e := k
  have t' : l ≤ y := by omega
  have n : IsHead a y := ⟨b',(p.kind t' b').symm.trans (q.head h.2.1).kind⟩
  have s := p.coherent
  have T : f (BLBMS.owner a x) = u :=
    (p.owner s.scope l' m).symm.trans (owner_equal h.1)
  have V : ∀ i, l ≤ i → i < a.length →
      (i+d ∈ BLBMS.heads b u ↔ i ∈ BLBMS.heads a (BLBMS.owner a x)) := by
    intro i v w
    rw [← T]
    rcases p.source.owner s.scope l' m with W|W
    · rw [W,p.start]; exact p.root_heads v w
    rw [p.lateEq W]
    exact p.heads W v (m.ownerCol s.scope).bound w
  apply p.seam l' (by omega) n
  apply s.next (m.ownerCol s.scope)
  refine ⟨m.at_owner s.scope,(V y t' b').mp h.2.1,by omega,?_⟩
  intro z U X
  have w := h.2.2.2 (z+d) ((V z (by omega) (head_within U).bound).mpr U) (by omega)
  omega

theorem Paste.result (p : Paste a b r l t d e f) : Coherent b := by
  refine ⟨p.form,?_⟩
  intro u x y q h
  have k := h.2.2.1
  have v := (head_within h.2.1).bound
  rcases Nat.lt_or_ge y (l+d) with s|s
  · have Q := p.cut.symm.key.col (Nat.lt_trans (head_mem h.2.1).1 s) q
    exact p.cut.seam p.baseOK.toForm (by omega) s (p.baseOK.next Q (p.cut.previous s h))
  obtain ⟨j,U,V,rfl⟩ := p.late s v
  rcases Nat.lt_or_ge x (l+d) with e|e
  · have A := (head_mem h.1).1
    have J : IsHead a j := ⟨V,(p.kind U V).symm.trans (q.head h.2.1).kind⟩
    have K := p.owner p.coherent.scope U J
    rw [owner_equal h.2.1] at K
    have X : u = t := by
      rcases p.source.owner p.coherent.scope U J with w|w
      · rwa [w,p.start] at K
      rw [p.lateEq w] at K; omega
    rw [X] at h
    have F := p.target.first (Nat.lt_of_le_of_lt s v)
    have H := head_spec.mp h.2.1
    have L := p.target.beginLt
    have C := H.1.right L s
    have D := C.depth
    have w := h.2.2.2 _ (head_spec.mpr ⟨C,by omega⟩) e
    have l' : j = l := by omega
    subst j
    exact p.joint e h
  obtain ⟨i,G,F,rfl⟩ := p.late e (by omega)
  exact p.inner G k q h F V

end BLBMS
