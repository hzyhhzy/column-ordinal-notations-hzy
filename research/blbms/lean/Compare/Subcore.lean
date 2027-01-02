import BLBMS.Gate
/-! An unmarked subheight inherits exactly the corresponding part of the core. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

theorem Face.inside (p : Face a h x) (m : ¬marked a x) (q : Face a x y) : Face a h y := by
  refine ⟨p.1.trans q.1,?_⟩
  intro z w g
  rcases g.chain q.1 with v|rfl|v
  · exact p.2 _ w v
  · exact m
  exact q.2 _ v g

theorem Face.outer (p : Face a h y) (u : Within a h x) (v : Within a x y) :
    Face a x y := ⟨v,fun z w => p.2 z (u.trans w)⟩

theorem Core.inside (p : Face a h x) (m : ¬marked a x) (q : Core a x y) : Core a h y := by
  induction q with
  | base e => exact .base ⟨p.inside m e.1,e.2⟩
  | next _ t u ih => exact .next ih t (Nat.lt_trans p.1.1 u)

theorem Core.outer (s : Form a) (p : Core a h y) (e : IsHead a x) (u : Within a h x)
    (v : Within a x y) : Core a x y := by
  induction p with
  | base t => exact .base ⟨t.1.outer u v,t.2⟩
  | next _ k _ ih => exact .next (ih (v.propagate e s k)) k v.1

theorem Core.floor (s : Form a) (v : Core a h y) (l : h<x) (p : x≤y) :
    ∃ z, Core a h z ∧ x ≤ z ∧ z ≤ y ∧ (cell a z).depth ≤ (cell a x).depth := by
  rcases Nat.lt_or_ge (cell a y).depth (cell a x).depth with j|j
  · exact ⟨_,v,p,Nat.le_refl _,Nat.le_of_lt j⟩
  obtain ⟨z,k,m,t⟩ := level_node s.scope (v.bound s) j
  rcases Nat.eq_or_lt_of_le k with rfl|k
  · exact ⟨_,v,p,Nat.le_refl _,Nat.le_of_eq t⟩
  have V : Within a z y := ⟨k,m⟩
  have q : x ≤ z := Nat.le_of_not_lt fun o => by have := (V.right o p).depth; omega
  have w := (v.region s).right (Nat.lt_of_lt_of_le l q) (Nat.le_of_lt k)
  have G := v.face s
  exact ⟨_,(G.container w V).clear (G.2 _ w V),q,Nat.le_of_lt k,Nat.le_of_eq t⟩

namespace Parallel
variable (p : Parallel a h b k f R)
include p

theorem less (u : Core a h x) (v : Core a h y) : f x < f y ↔ x<y := by
  refine ⟨fun w => ?_,p.strict u v⟩
  rcases Nat.lt_trichotomy x y with o|rfl|o
  · exact o
  · omega
  have := p.strict v u o
  omega

theorem leq (u : Core a h x) (v : Core a h y) : f x ≤ f y ↔ x≤y :=
  by simpa only [Nat.not_lt] using not_congr (p.less v u)

theorem within_iff (s : Form a) (S : Form b) (u : Core a h x) (v : Core a h y) :
    Within b (f x) (f y) ↔ Within a x y := by
  constructor
  · intro w
    have e := (p.less u v).mp w.1
    refine ⟨e,(past_spec e (v.bound s)).mpr ?_⟩
    intro j g l
    obtain ⟨z,q,o,r,t⟩ := v.floor s (Nat.lt_trans (u.region s).1 g) l
    have := (w.right (p.strict u q (Nat.lt_of_lt_of_le g o)) ((p.leq q v).mpr r)).depth
    have := p.depth u
    have := p.depth q
    omega
  intro w
  have e := p.strict u v w.1
  refine ⟨e,(past_spec e ((p.image v).bound S)).mpr ?_⟩
  intro j g l
  obtain ⟨z,q,o,r,t⟩ := (p.image v).floor S (Nat.lt_trans ((p.image u).region S).1 g) l
  obtain ⟨i,n,rfl⟩ := p.onto q
  have := (w.right ((p.less u n).mp (Nat.lt_of_lt_of_le g o)) ((p.leq n v).mp r)).depth
  have := p.depth u
  have := p.depth n
  omega

theorem head_mem_iff (s : Form a) (S : Form b) (u : Core a h x) (v : Core a h y) :
    f y ∈ heads b (f x) ↔ y ∈ heads a x := by
  rw [head_spec,head_spec,p.within_iff s S u v]
  have := p.depth u
  have := p.depth v
  exact and_congr_right fun _ => by omega

end Parallel
end BLBMS
