import Bound.CountableImage
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

structure Tower (L : Recipe W) (G : Obj D) (K : Space D) (g b c : Obj D) : Prop where
  scope : Prepared W 1 K
  real : W.has G
  small : Sub G (omegaObj D)
  unique : Systematic L G
  top : W.has b
  table : W.has g
  limit : Admits b
  records : L.Records G b g
  stable : Stable (Ask g) (ordinal K) c b

structure Mirror (L : Recipe W) (G : Obj D) (K : Space D) (g b c : Obj D)
    (A B : Space D) (t : Obj D) (f : Obj D → Obj D) : Prop extends Tower L G K g b c where
  map : Image W K A B L t f
  hasG : mem G t
  hasg : mem g t
  hasb : mem b t
  hasc : mem c t

namespace Tower
variable (P : Tower L G K g b c)
include P

theorem root : Admits (ordinal K) :=
  ⟨(limit_iff K).mpr P.scope.toWorking.is_limit,P.scope.toWorking.omega_lt⟩

theorem root_lt : mem (ordinal K) b :=
  P.limit.ord.1 _ P.stable.2.2.1 _ P.stable.2.1

theorem mirror (m : mem x (ordinal K)) :
    ∃ A B t f, Mirror L G K g b c A B t f ∧ mem x t := by
  obtain ⟨A,B,t,f,I,u,v,w,j,h⟩ := seed_image L P.scope P.real P.table P.top
    (Scope.down P.top P.stable.2.2.1) m
  exact ⟨_,_,_,_,⟨P,I,u,v,w,j⟩,h⟩

end Tower

namespace Mirror
variable (J : Mirror L G K g b c A B t f)
include J

theorem upper : mem (f b) (ordinal K) := J.map.down J.hasb J.limit.ord
theorem low : mem (f b) b := J.limit.ord.1 _ J.root_lt _ J.upper

theorem smallBase : Admits (f (ordinal K)) :=
  (J.map.checks.2.2.1 J.map.kappa).mp J.toTower.root
theorem smallTip : Admits (f b) := (J.map.checks.2.2.1 J.hasb).mp J.limit

theorem initial : L.Records G (f b) (f g) := by
  have Q := (J.map.checks.1 J.hasG J.hasb J.hasg).mp J.records
  rwa [J.map.real_same J.hasG J.small] at Q

theorem same (l : mem a (f b) ∨ a=f b) :
    Run (Ask g) a p i x ↔ Run (Ask (f g)) a p i x := by
  have M : mem a b := l.elim (fun h => J.limit.ord.1 _ J.low _ h) (fun e => e.symm ▸ J.low)
  exact J.records.run J.initial J.scope.toWorking.numbers J.table
    (J.map.has J.scope.first.1 J.hasg) J.top J.limit.ord J.smallTip.ord (.inl M) l

theorem retained : Stable (Ask g) (f (ordinal K)) (f c) (f b) := by
  obtain ⟨m,l,v,w⟩ :=
    (J.map.checks.2.1 J.hasg J.map.kappa J.hasc J.hasb).mp J.stable
  exact ⟨m,l,v,fun _ d _ k =>
    (J.same (.inl v)).trans ((w _ d _ k).trans (J.same (.inr rfl)).symm)⟩

theorem exists_same :
    Works (Ask g) (f (ordinal K)) (f b) i ↔ Works (Ask (f g)) (f (ordinal K)) (f b) i :=
  exists_congr fun _ => and_congr Iff.rfl (J.same (.inr rfl))

theorem below (l : before i (f (ordinal K)))
    (q : Run (Ask g) (f b) (f (ordinal K)) i x) (h : Run (Ask g) b (ordinal K) i y) :
    mem y t ∧ f y=x := by
  have F := J.scope.first.1
  obtain ⟨w,k,e,r⟩ := J.map.trace F J.hasg J.hasb l ((J.same (.inr rfl)).mp q)
  have j := (J.map.fixed F l).2.1
  have u := J.unique J.table J.top J.limit.ord J.records J.limit J.toTower.root
    J.toTower.root_lt j (.inr rfl) r h
  exact u ▸ (show mem w t ∧ f w=x from ⟨k,e⟩)

theorem lower (h : Along (Ask g) (f (ordinal K)) (f b) (Ask g) (ordinal K)
    b (f (ordinal K)) x y) : mem y t ∧ f y=x := by
  obtain ⟨i,v,q,r⟩ := h
  exact J.below v q r

theorem similar : Similar (Ask g) (f (ordinal K)) (f b) (Ask g) (ordinal K) b (f (ordinal K)) := by
  refine ⟨fun _ l => J.exists_same.trans (J.map.reflects J.scope.first.1 J.hasg J.hasb l),?_⟩
  intro x _ y _ k
  obtain ⟨m,rfl⟩ := J.lower k
  refine ⟨(J.map.checks.2.2.1 m).symm,?_⟩
  intro u _ v _ l
  obtain ⟨n,rfl⟩ := J.lower l
  exact ⟨J.map.inject m n,J.map.order m n⟩

end Mirror
#print axioms Mirror.similar
end GapStudy.ThreeSort.Local.Obj.BLBMS
