import Bound.MirrorTerms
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


def EntryPoint (Δ : Oracle D) (p a : Obj D) := ∃ c, before c a ∧ Stable Δ p c a

def Candidate (Δ : Oracle D) (κ b p a : Obj D) :=
  Admits p ∧ Admits a ∧ mem p a ∧ mem a κ ∧ EntryPoint Δ p a ∧ Arc Δ p a κ b

theorem EntryPoint.witness (h : EntryPoint Δ p a) : ∃ c, Stable Δ p c a := by
  obtain ⟨c,_,v⟩ := h; exact ⟨c,v⟩

theorem Candidate.step (h : Candidate Δ r b p a) (l : mem a q) (k : Candidate Δ r b q c) :
    Arc Δ p a q c := by
  have L := earlier (k.1.ord.1 _ l _ h.2.2.1)
  exact Similar.trans h.2.2.2.2.2 (Similar.symm (Similar.restrict k.2.2.2.2.2 L))

theorem Tower.points (s : Tower L G K g b c) (m : mem x (ordinal K)) :
    ∃ p a, mem x p ∧ Candidate (Ask g) (ordinal K) b p a := by
  obtain ⟨A,B,t,f,J,X⟩ := s.mirror m
  have E := J.retained
  exact ⟨_,_,J.map.passes s.scope.first.1 X m,J.smallBase,J.smallTip,
    J.smallTip.ord.1 _ E.2.2.1 _ E.2.1,J.upper,⟨_,earlier E.2.2.1,E⟩,J.similar⟩

theorem Tower.exists (L : Recipe W) (d : Prepared W 1 K) (s : W.has G) (v : Sub G (omegaObj D))
    (det : Systematic L G) (mono : PersistentRun L G) :
    ∃ g b c, Tower L G K g b c := by
  obtain ⟨b,c,g,h,t,m,q,k⟩ := stable_exists L d s det mono
  exact ⟨g,b,c,d,s,v,det,h,t,m,q,k⟩

theorem abundant (L : Recipe W) (d : Prepared W 1 K) (s : W.has G) (v : Sub G (omegaObj D))
    (det : Systematic L G) (mono : PersistentRun L G) :
    ∃ g b c, Tower L G K g b c ∧ ∀ x, mem x (ordinal K) →
      ∃ p a, mem x p ∧ Candidate (Ask g) (ordinal K) b p a := by
  obtain ⟨g,b,c,h⟩ := Tower.exists L d s v det mono
  exact ⟨g,b,c,h,fun _ => h.points⟩

#print axioms abundant
#print axioms Candidate.step
end GapStudy.ThreeSort.Local.Obj.BLBMS
