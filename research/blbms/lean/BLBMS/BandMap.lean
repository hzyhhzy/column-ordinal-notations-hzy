import BLBMS.Band
/-! The gaps do not change containment, visibility or sibling order
between retained vertices. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}


structure BandMap (a : Graph) (l : Nat) (K : Nat → Prop)
    (b : Graph) (m : Nat) (L : Nat → Prop) (F : Nat → Nat) : Prop where
  src : Band a l K
  dst : Band b m L
  image : ∀ ⦃x⦄, K x → L (F x)
  onto : ∀ ⦃y⦄, L y → ∃ x, K x ∧ F x=y
  strict : ∀ ⦃x y⦄, K x → K y → x<y → F x<F y
  kind : ∀ ⦃x⦄, K x → (cell a x).column=(cell b (F x)).column
  mark : ∀ ⦃x⦄, K x → (marked a x ↔ marked b (F x))
  delta : ∀ ⦃x y⦄, K x → K y →
    (cell a x).depth + (cell b (F y)).depth = (cell b (F x)).depth + (cell a y).depth

namespace BandMap
variable (D : BandMap a l K b m L F)
include D

theorem lt (u : K x) (v : K y) : F x<F y ↔ x<y := by
  refine ⟨fun h => ?_,D.strict u v⟩
  rcases Nat.lt_trichotomy x y with t|rfl|t
  · exact t
  · omega
  have := D.strict v u t; omega

theorem le (u : K x) (v : K y) : F x≤F y ↔ x≤y :=
  by have := D.lt v u; omega

theorem eq (u : K x) (v : K y) : F x=F y ↔ x=y :=
  ⟨fun t => Nat.le_antisymm ((D.le u v).mp (Nat.le_of_eq t))
    ((D.le v u).mp (Nat.le_of_eq t.symm)),congrArg _⟩

theorem col (u : K x) (v : IsCol a x) : IsCol b (F x) :=
  ⟨D.dst.bound (D.image u),(D.kind u).symm.trans v.kind⟩

theorem head (u : K x) (v : IsHead a x) : IsHead b (F x) :=
  ⟨D.dst.bound (D.image u),(D.kind u).symm.trans v.kind⟩

theorem back : ∃ G, BandMap b m L a l K G ∧ ∀ ⦃x⦄, K x → G (F x)=x := by
  have H (i : Nat) : ∃ j, L i → K j ∧ F j=i := by
    by_cases c : L i
    · obtain ⟨j,t,e⟩ := D.onto c
      exact ⟨j,fun _ => ⟨t,e⟩⟩
    exact ⟨0,fun v => (c v).elim⟩
  let G := fun i => Classical.choose (H i)
  have t {i} (q : L i) : K (G i) ∧ F (G i)=i := (Classical.choose_spec (H i)) q
  have f {x} (u : K x) : G (F x)=x :=
    (D.eq (t (D.image u)).1 u).mp (t (D.image u)).2
  refine ⟨G,⟨D.dst,D.src,fun _ k => (t k).1,fun x h => ⟨_,D.image h,f h⟩,?_,?_,?_,?_⟩,
    fun _ => f⟩
  · intro i j u v e
    exact (D.lt (t u).1 (t v).1).mp (by rw [(t u).2,(t v).2]; exact e)
  · intro i u
    exact ((D.kind (t u).1).trans (by rw [(t u).2])).symm
  · intro i u
    have g := D.mark (t u).1
    rw [(t u).2] at g; exact g.symm
  intro i j u v
  have g := D.delta (t u).1 (t v).1
  rw [(t u).2,(t v).2] at g; exact g.symm

theorem carry (u : K x) (v : K y) (w : Within a x y) : Within b (F x) (F y) := by
  have e := D.strict u v w.1
  refine ⟨e,(past_spec e (D.dst.bound (D.image v))).mpr ?_⟩
  intro j k h
  obtain ⟨z,q,r,t,d⟩ := D.dst.floor (Nat.le_trans (D.dst.lo (D.image u)) (Nat.le_of_lt k))
    h (D.image v)
  obtain ⟨s,m,rfl⟩ := D.onto q
  have J := (D.lt u m).mp (Nat.lt_of_lt_of_le k r)
  have X := (w.right J ((D.le m v).mp t)).depth
  have := D.delta u m
  omega

theorem within (u : K x) (v : K y) : Within b (F x) (F y) ↔ Within a x y := by
  obtain ⟨G,H,t⟩ := D.back
  exact ⟨fun k => by simpa only [t u,t v] using H.carry (D.image u) (D.image v) k,D.carry u v⟩

theorem mem (u : K x) (v : K y) : F y ∈ heads b (F x) ↔ y ∈ heads a x := by
  rw [head_spec,head_spec,D.within u v]
  have := D.delta u v
  exact and_congr_right fun _ => by omega

theorem see (u : K x) (v : K y) (q : x ∈ visible a y) : F x ∈ visible b (F y) := by
  obtain ⟨e,c,w⟩ := visible_mem.mp q
  refine visible_mem.mpr ⟨D.strict u v e,(D.kind u).symm.trans c,?_⟩
  intro j k h
  obtain ⟨z,q,r,t,d⟩ := D.dst.floor (Nat.le_trans (D.dst.lo (D.image u)) (Nat.le_of_lt k))
    h (D.image v)
  obtain ⟨s,m,rfl⟩ := D.onto q
  have X := w s ((D.lt u m).mp (Nat.lt_of_lt_of_le k r)) ((D.le m v).mp t)
  have := D.delta u m
  omega

theorem vis (u : K x) (v : K y) : F x ∈ visible b (F y) ↔ x ∈ visible a y := by
  obtain ⟨G,H,t⟩ := D.back
  exact ⟨fun k => by simpa only [t u,t v] using H.see (D.image u) (D.image v) k,D.see u v⟩

end BandMap
#print axioms BandMap.vis
end BLBMS
