import BLBMS.Skeleton
/-! Transport for an intact block. The correspondence of adjacent
seams only needs equality of the two Boolean path flags. -/
namespace BLBMS
set_option autoImplicit false

structure Whole (a : Graph) (h : Nat) (b : Graph) (k : Nat) (f : Nat → Nat) : Prop where
  source : Coherent a
  target : Coherent b
  left : IsHead a h
  right : IsHead b k
  root : f h = k
  image : ∀ ⦃x⦄, Within a h x → Within b k (f x)
  onto : ∀ ⦃y⦄, Within b k y → ∃ x, Within a h x ∧ f x = y
  strict : ∀ ⦃x y⦄, Within a h x → Within a h y → x < y → f x < f y
  depth : ∀ ⦃x⦄, Within a h x →
    (cell a x).depth+(cell b k).depth = (cell b (f x)).depth+(cell a h).depth
  kind : ∀ ⦃x⦄, Within a h x → (cell a x).column = (cell b (f x)).column
  mark : ∀ ⦃x⦄, Within a h x → (marked a x ↔ marked b (f x))
  bound : ∀ ⦃x⦄, Within a h x → IsHead a x → (dest a x ≤ h ↔ dest b (f x) ≤ k)
  edge : ∀ ⦃x⦄, Within a h x → IsHead a x → f (dest a x) = dest b (f x)
  parents : ∀ ⦃x y⦄, Within a h x → Within a h y → IsHead a x → IsHead a y →
    (parent a y = parent a x ↔ parent b (f y) = parent b (f x))
  flags : ∀ ⦃x y⦄, Within a h x → Within a h y → IsHead a x → NextHead a (owner a x) y x →
    ∃ z v d, Ray a y (parent a x) z d ∧ Ray b (f y) (parent b (f x)) v d

variable {a b : Graph} {h k x y t z v : Nat} {f : Nat → Nat} {d : Bool}

theorem NextHead.unique (u : NextHead a t y x) (w : NextHead a t z x) : y = z := by
  rcases Nat.lt_trichotomy y z with l|l|l
  · exact (Nat.not_le_of_lt w.2.2.1 (u.2.2.2 _ w.1 l)).elim
  · exact l
  exact (Nat.not_le_of_lt u.2.2.1 (w.2.2.2 _ u.1 l)).elim

theorem NextHead.bound_iff (u : NextHead a (owner a x) y x) (s : Coherent a)
    (e : IsHead a x) (q : Ray a y (parent a x) z d) : BoundLeft a x ↔ d = false := by
  constructor
  · rintro ⟨w,m,r⟩
    have := u.unique m
    subst w
    exact (q.unique s.toForm r).2
  intro l
  subst d
  obtain ⟨w,c,R,g⟩ := s.next (e.ownerCol s.scope) u
  obtain ⟨rfl,rfl⟩ := q.unique s.toForm R
  change z = dest a x at g
  exact ⟨_,u,g ▸ q⟩

theorem Within.parent (p : Within a h x) (s : Form a) (e : IsHead a x) (j : IsHead a h) :
    Within a h (owner a x) :=
  (p.container (e.at_owner s.scope)).resolve_left fun q => j.not_col (q.symm ▸ e.ownerCol s.scope)

namespace Whole
variable (p : Whole a h b k f)
include p

theorem lt (u : Within a h x) (v : Within a h y) : f x < f y ↔ x < y := by
  refine ⟨fun q => ?_,p.strict u v⟩
  rcases Nat.lt_trichotomy x y with l|l|l
  · exact l
  · subst y; omega
  have := p.strict v u l; omega

theorem within (u : Within a h x) (v : Within a h y) :
    Within a x y ↔ Within b (f x) (f y) := by
  have U := p.image u
  have V := p.image v
  have D := p.depth u
  constructor
  · intro r
    have l := p.strict u v r.1
    refine ⟨l,(past_spec l V.bound).mpr ?_⟩
    intro w m n
    obtain ⟨i,g,rfl⟩ := p.onto (V.right (Nat.lt_trans U.1 m) n)
    have := (r.right ((p.lt u g).mp m) (Nat.le_of_not_lt fun e =>
      Nat.not_le_of_lt (p.strict v g e) n)).depth
    have := p.depth g
    omega
  intro r
  have l := (p.lt u v).mp r.1
  refine ⟨l,(past_spec l v.bound).mpr ?_⟩
  intro w m n
  have g := v.right (Nat.lt_trans u.1 m) n
  have := (r.right (p.strict u g m) (Nat.le_of_not_lt fun e =>
    Nat.not_le_of_lt ((p.lt v g).mp e) n)).depth
  have := p.depth g
  omega

theorem mem (u : Within a h x) (v : Within a h y) :
    y ∈ heads a x ↔ f y ∈ heads b (f x) := by
  rw [head_spec,head_spec,p.within u v]
  have := p.depth u
  have := p.depth v
  exact and_congr_right fun _ => by omega

theorem face (u : Within a h x) : Face a h x ↔ Face b k (f x) := by
  constructor
  · intro g
    refine ⟨p.image u,?_⟩
    intro z w n m
    obtain ⟨i,l,rfl⟩ := p.onto w
    exact g.2 _ l ((p.within l u).mpr n) ((p.mark l).mpr m)
  intro g
  exact ⟨u,fun _ l n m => g.2 _ (p.image l) ((p.within l u).mp n) ((p.mark l).mp m)⟩

theorem head (u : Within a h x) (e : IsHead a x) : IsHead b (f x) :=
  ⟨(p.image u).bound,(p.kind u).symm.trans e.kind⟩

theorem own (u : Within a h x) (e : IsHead a x) : owner b (f x) = f (owner a x) :=
  owner_equal ((p.mem (u.parent p.source.toForm e p.left) u).mp (e.at_owner p.source.scope))

theorem next (u : Within a h x) (v : Within a h y) (e : IsHead a x) :
    NextHead a (owner a x) y x ↔ NextHead b (owner b (f x)) (f y) (f x) := by
  have A := u.parent p.source.toForm e p.left
  have B := p.image A
  rw [p.own u e,NextHead,NextHead,p.mem A v,p.mem A u,p.lt v u]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro m z g d
    obtain ⟨i,l,rfl⟩ := p.onto (B.trans (head_within g))
    exact Nat.le_of_not_lt fun w => Nat.not_le_of_lt ((p.lt l u).mp w)
      (m _ ((p.mem A l).mpr g) ((p.lt v l).mp d))
  intro m z g d
  have l := A.trans (head_within g)
  exact Nat.le_of_not_lt fun w => Nat.not_le_of_lt (p.strict l u w)
    (m _ ((p.mem A l).mp g) (p.strict v l d))

theorem later (u : Within a h x) (e : IsHead a x) : Later a x ↔ Later b (f x) := by
  have A := u.parent p.source.toForm e p.left
  have C := e.ownerCol p.source.scope
  rw [Later,Later,p.own u e]
  constructor
  · rintro ⟨y,m,l,j⟩
    have v := A.trans (head_within m)
    exact ⟨_,(p.mem A v).mp m,p.strict u v l,(p.parents u v e (C.head m)).mp j⟩
  rintro ⟨y,m,l,j⟩
  obtain ⟨i,v,rfl⟩ := p.onto ((p.image A).trans (head_within m))
  have n := (p.mem A v).mpr m
  exact ⟨_,n,(p.lt u v).mp l,(p.parents u v e (C.head n)).mpr j⟩

theorem boundLeft (u : Within a h x) (e : IsHead a x) :
    BoundLeft a x ↔ BoundLeft b (f x) := by
  have A := u.parent p.source.toForm e p.left
  have E := p.head u e
  have H (y) (v : Within a h y) (n : NextHead a (owner a x) y x) :
      BoundLeft a x ↔ BoundLeft b (f x) := by
    obtain ⟨_,_,_,j,l⟩ := p.flags u v e n
    exact (n.bound_iff p.source e j).trans (((p.next u v e).mp n).bound_iff p.target E l).symm
  constructor
  · intro m
    obtain ⟨y,n,_⟩ := id m
    exact (H _ (A.trans (head_within n.1)) n).mp m
  intro m
  obtain ⟨y,n,_⟩ := id m
  have j := n.1
  rw [p.own u e] at j
  obtain ⟨i,v,rfl⟩ := p.onto ((p.image A).trans (head_within j))
  exact (H _ v ((p.next u v e).mpr n)).mpr m

theorem anchor (u : Within a h x) : Anchor a h x ↔ Anchor b k (f x) := by
  rw [Anchor,Anchor,p.face u,Required,Required,p.mark u]
  rcases vertex u.bound with m|m
  · have J := (not_congr (p.mark u)).mp (m.clear p.source.toForm)
    simp [J]
  rw [p.later u m,p.boundLeft u m]

theorem skeleton : Skeleton a h b k f := by
  refine ⟨p.source.toForm,p.target.toForm,p.left,p.right,p.root,fun _ x => (p.face x.1).mp x,
    fun _ x => (p.anchor x.1.1).mp x,?_,fun _ _ x y => p.strict x.1 y.1,fun _ x => p.depth x.1,
    fun _ x => p.kind x.1,fun _ x => p.mark x.1,fun _ x => p.bound x.1,fun _ x => p.edge x.1⟩
  intro y v
  obtain ⟨i,u,rfl⟩ := p.onto v.1.1
  exact ⟨i,(p.anchor u).mpr v,rfl⟩

end Whole
end BLBMS
