import Bound.Spectrum
/-! Collapse the table itself, together with two endpoints and a
lower bound in the first uncountable ordinal. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

def Limited (W : Scope D) (s : Obj D) := W.has s ∧ Countable W s

theorem Limited.add (d : Prepared W 1 K) (m : Limited W t) (l : W.has x) :
    Limited W (adj t x) :=
  ⟨Scope.adj m.1 l,countable_adj (r:=0) d.toWorking.numbers d.toWorking.schemas m.1 l m.2⟩

theorem produce (L : Recipe W) (d : Prepared W 1 K)
    (h : Limited W a) (v : Sub (omegaObj D) a) (o : mem (omegaObj D) a)
    (k : mem (ordinal K) a) :
    ∃ A B t f, Image W K A B L t f ∧ Sub a t := by
  have D₀ := d.toWorking
  have N := D₀.numbers
  obtain ⟨A,H,R,I⟩ := high_cover (r:=0) d h.1
  have l := (limit_iff _).mp R.1
  have s := stage_setting (r:=0) D₀.schemas N l (Scope.lower_level H) N.reservoir
  have U := full_demand (r:=0) D₀ s (ordinal_lt.mp R.2.1)
  have E := (Demand.pair s).and s (U.and s (sounding_demand L s))
  have Y : Sub a (level A) := fun _ m => (mem_level _ _).mpr (I.down m)
  obtain ⟨B,t,f,C,m,_,p,_,J,T,F⟩ := condense s h.1 Y h.2 E
  have q := v.trans m
  have c := T q
  have w := ((mem_ordinal _ _).mp D₀.omega_lt).1
  have Z : Based t f :=
    ⟨J,m _ o,c.fix D₀.first.1 C (m _ o) w,fun i => ⟨q _ (nat_mem D i),
      c.fix D₀.first.1 C (q _ (nat_mem D i)) (w.down (nat_mem _ _))⟩⟩
  exact ⟨A,B,t,f,⟨C,Z,c,(D₀.member_iff (ordinal_ord B)).mpr p,m _ k,F C Z⟩,m⟩

theorem seed_image (L : Recipe W) (d : Prepared W 1 K) (s : W.has G) (v : W.has g)
    (h : W.has b) (k : W.has c) (q : mem x (ordinal K)) :
    ∃ A B t f, Image W K A B L t f ∧ mem G t ∧ mem g t ∧ mem b t ∧ mem c t ∧ mem x t := by
  have n := d.toWorking.numbers.omega
  have u : Limited W (omegaObj D) := ⟨n,Covers.refl n⟩
  have r := d.first.1
  have a := (((((((u.add d n).add d r).add d s).add d v).add d h).add d k).add d (Scope.down r q))
  obtain ⟨A,B,t,f,C,m⟩ := produce L d a
    (by intro _ j; simp only [mem_adj]; tauto)
    (by simp only [mem_adj]; tauto) (by simp only [mem_adj]; tauto)
  exact ⟨A,B,t,f,C,by
    refine ⟨m _ ?_,m _ ?_,m _ ?_,m _ ?_,m _ ?_⟩ <;> simp only [mem_adj] <;> tauto⟩

namespace Image
variable (C : Image W K A B L t f)
include C

theorem here_same (h : Here x) : mem x t ∧ f x=x := by
  obtain ⟨i,rfl⟩ := (numbers _).mp h
  exact C.based.count i

theorem real_same (h : mem G t) (s : Sub G (omegaObj D)) : f G=G := by
  apply extensional
  intro x
  rw [C.rule G h]
  constructor
  · rintro ⟨z,_,m,rfl⟩
    rw [(C.here_same (s _ m)).2]; exact m
  intro m
  have p := C.here_same (s _ m)
  exact ⟨_,p.1,m,p.2⟩

theorem passes (s : W.has (ordinal K)) (h : mem x t) (l : mem x (ordinal K)) :
    mem x (f (ordinal K)) := by
  have q := (C.member h C.kappa).mpr l
  rwa [C.full.fix s C.toCondensed h ((mem_ordinal _ _).mp l).1] at q

theorem has (s : W.has (ordinal K)) (h : mem x t) : W.has (f x) :=
  Scope.lower s (Obj.trans ((before_ordinal _ _).mpr (C.iso.image _ ⟨h,C.inside h⟩))
    (earlier C.small))

end Image
#print axioms seed_image
end GapStudy.ThreeSort.Local.Obj.BLBMS
