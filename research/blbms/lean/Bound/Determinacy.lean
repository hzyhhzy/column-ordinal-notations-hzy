import Bound.Evaluate
/-! The recursive application primitive refers only to lower endpoints.
A single bounded induction gives determinacy at every represented
stage, including the bound itself. -/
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

variable {δ : X → Oracle D} {m n : ℕ} {U : Obj D → Obj D → Prop}
variable {F : Obj D → Obj D → Obj D → Prop}
variable {E : Engine W} {V : Obj D → Obj D → Prop}

def UniqueAt (Δ : Oracle D) (b : Obj D) :=
  ∀ p, before p b → ∀ i, before i p → ∀ x, before x b → ∀ y, before y b →
    Run Δ b p i x → Run Δ b p i y → x=y

theorem unique_test (d : Numerical W) (a : Refers W τ u) (l : Refers W τ v) :
    Testable W τ (fun x => UniqueAt (Ask (u x)) (v x)) := by
  unfold UniqueAt
  repeat' first | apply run_test d | bounded_step

namespace Implements
variable (e : Implements L E)
include e

theorem uniqueAt (r : L.Records G z g) (n : Numerical W)
    (h : W.has g) (w : W.has z) (o : Ordinal z) (m : mem b z ∨ b=z) :
    UniqueAt (Ask g) b := by
  have u := Scope.adj w w
  have F : Fast W (OneArg D) (UniqueAt (Ask g)) :=
    (plain2 (F:=fun g => UniqueAt (Ask g)) (fun g a => unique_test n g a)
      (Mark.const h) (Mark.id W)).fast
  refine (well_mem u).induct u (F.sep u) ?_ b ((mem_adj _ _ _).mpr m)
  intro a k ih p v i _ x _ y _ f t
  have Y := (mem_adj _ _ _).mp k
  have J : PriorUnique (Ask g) a := by
    intro d p i x y _ l _ r q P Q
    exact ih _ ((mem_adj _ _ _).mpr (.inl (on_stage o Y l))) l p (earlier r) i q
      x P.low y Q.low P Q
  have D := (e.evaluates r Y).mp f
  have T := (e.evaluates r Y).mp t
  have M := Scope.down u k
  exact D.2.2.2.unique (Scope.lower M v) M (E.op_single J) T.2.2.2

theorem systematic (n : Numerical W) (G : Obj D) : Systematic L G := by
  intro g z h w o r b p i x y _ _ k l m f t
  exact e.uniqueAt r n h w o m _ (earlier k) _ l _ f.low _ t.low f t

theorem tower (d : Prepared W 1 K) (s : W.has G) (v : Sub G (omegaObj D)) :
    ∃ g b c, Tower L G K g b c :=
  Tower.exists L d s v (e.systematic d.toWorking.numbers G) (e.persists G)

theorem points (d : Prepared W 1 K) (s : W.has G) (v : Sub G (omegaObj D)) :
    ∃ g b c, Tower L G K g b c ∧ ∀ x, mem x (ordinal K) →
      ∃ p a, mem x p ∧ Candidate (Ask g) (ordinal K) b p a :=
  abundant L d s v (e.systematic d.toWorking.numbers G) (e.persists G)
end Implements

#print axioms Implements.points
end GapStudy.ThreeSort.Local.Obj.BLBMS
