import Bound.Arcs
import Bound.Reflect
import ZThree.Overlap
/-! Five bounded tests suffice for the basic reflection argument.
Only the ordinary channel is required along the initial chain. -/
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

theorem works_test (d : Numerical W) (h : Refers W τ u) (l : Refers W τ v)
    (m : Refers W τ w) (j : Refers W τ u₁) :
    Testable W τ (fun x => Works (Ask (u x)) (v x) (w x) (u₁ x)) := by
  unfold Works
  repeat' first | apply run_test d | bounded_step

def Sounding (L : Recipe W) (t : Obj D) (f : Obj D → Obj D) :=
  (∀ {G b g}, mem G t → mem b t → mem g t →
    (L.Records G b g ↔ L.Records (f G) (f b) (f g))) ∧
  (∀ {g p c b}, mem g t → mem p t → mem c t → mem b t →
    (Stable (Ask g) p c b ↔ Stable (Ask (f g)) (f p) (f c) (f b))) ∧
  (∀ {x}, mem x t → (Admits x ↔ Admits (f x))) ∧
  (∀ {g p a i}, mem g t → mem p t → mem a t → mem i t →
    (Works (Ask g) p a i ↔ Works (Ask (f g)) (f p) (f a) (f i))) ∧
  (∀ {g a p i x}, mem g t → mem a t → mem p t → mem i t → mem x t →
    (Run (Ask g) a p i x ↔ Run (Ask (f g)) (f a) (f p) (f i) (f x)))

theorem sounding_demand (L : Recipe W) (s : Setting W (level A) μ) :
    Demand W (level A) μ (fun t => ∀ {B f},
      Condensed W A B t f → Based t f → Sounding L t f) := by
  have d := s.numerical
  have P := reflect3 (F:=L.Records) s (fun a b c => L.records_test d a b c)
  have Q := reflect4 (F:=fun g => Stable (Ask g)) s (fun a b c e => stable_test d a b c e)
  have R := reflect1 (F:=Admits) s (fun a => Refers.admits d a)
  have S := reflect4 (F:=fun g => Works (Ask g)) s (fun a b c e => works_test d a b c e)
  have T := reflect5 (F:=fun g => Run (Ask g)) s (fun a b c e m => run_test d a b c e m)
  refine (P.and s (Q.and s (R.and s (S.and s T)))).weaken ?_
  rintro t _ _ ⟨p,q,r,u,v⟩ B f C b
  exact ⟨@p B f C b,@q B f C b,@r B f C b,@u B f C b,@v B f C b⟩

structure Image (W : Scope D) (K A B : Space D) (L : Recipe W)
    (t : Obj D) (f : Obj D → Obj D) : Prop extends Condensed W A B t f where
  based : Based t f
  full : FullBelow K t
  small : mem (ordinal B) (ordinal K)
  kappa : mem (ordinal K) t
  checks : Sounding L t f

namespace Image
variable (C : Image W K A B L t f)
include C

theorem down (h : mem x t) (m : Ordinal x) : mem (f x) (ordinal K) :=
  (ordinal_ord _).1 _ C.small _ (C.coneMap.image h
    ((mem_ordinal _ _).mpr ⟨C.inside h,m⟩))

theorem fixed (u : W.has (ordinal K)) (l : before i (f (ordinal K))) :
    mem i t ∧ before i (ordinal K) ∧ f i=i := by
  obtain ⟨V,h⟩ := all_ordinals (C.ordinal C.kappa (ordinal_ord _))
  rw [←h] at l
  obtain ⟨s,m⟩ := (fixed_segment u C.full C.toCondensed C.kappa h.symm).mp
    ((before_ordinal _ _).mp l)
  exact ⟨s,(before_ordinal _ _).mpr m,C.full.fix u C.toCondensed s m⟩

theorem reflects (u : W.has (ordinal K)) (v : mem g t) (m : mem b t)
    (l : before i (f (ordinal K))) :
    Works (Ask (f g)) (f (ordinal K)) (f b) i ↔ Works (Ask g) (ordinal K) b i := by
  obtain ⟨p,_,r⟩ := C.fixed u l
  have q := C.checks.2.2.2.1 v C.kappa m p
  rw [r] at q
  exact q.symm

theorem trace (u : W.has (ordinal K)) (v : mem g t) (m : mem b t)
    (l : before i (f (ordinal K))) (q : Run (Ask (f g)) (f b) (f (ordinal K)) i x) :
    ∃ w, mem w t ∧ f w=x ∧ Run (Ask g) b (ordinal K) i w := by
  obtain ⟨p,_,r⟩ := C.fixed u l
  obtain ⟨w,n,rfl⟩ := C.iso.onto _ ((C.iso.image _ ⟨m,C.inside m⟩).before q.low)
  have j := C.checks.2.2.2.2 v m C.kappa p n.1
  rw [r] at j
  exact ⟨_,n.1,rfl,j.mpr q⟩
end Image

#print axioms sounding_demand
end GapStudy.ThreeSort.Local.Obj.BLBMS
