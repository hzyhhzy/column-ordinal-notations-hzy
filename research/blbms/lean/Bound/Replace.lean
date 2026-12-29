import Bound.Data
/-! Ordinary arcs and their action on the earlier partners depend
only on the indicated computations. -/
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


def SameValues (Δ : Oracle D) (p a : Obj D) (Θ : Oracle D) (b : Obj D) :=
  ∀ i, before i p → ∀ x, (Run Δ a p i x ↔ Run Θ b p i x)

theorem Stable.change (s : Stable Δ p c a) : SameValues Δ p c Δ a :=
  fun _ m _ => ⟨fun k => s.run k m,fun k => (s.2.2.2 _ m _ k.low).mpr k⟩

namespace SameValues
variable (s : SameValues Δ p a Θ a')
include s

theorem symm : SameValues Θ p a' Δ a := fun _ m _ => (s _ m _).symm

theorem works (m : before i p) : Works Δ p a i ↔ Works Θ p a' i := by
  constructor
  · rintro ⟨x,_,k⟩; exact ((s _ m _).mp k).works
  rintro ⟨x,_,k⟩; exact ((s _ m _).mpr k).works

theorem hull : InHull Δ p a x ↔ InHull Θ p a' x :=
  exists_congr fun i => and_congr_right fun m => s i m _

theorem along (t : SameValues Δ q b Θ b') (l : before p q) :
    Along Δ p a Δ q b p x y ↔ Along Θ p a' Θ q b' p x y :=
  exists_congr fun i => and_congr_right fun m => and_congr (s i m _) (t i (Obj.trans m l) _)

theorem transfer (t : SameValues Δ q b Θ b') (l : before p q) (e : Arc Δ p a q b) :
    Arc Θ p a' q b' := by
  refine ⟨fun _ m => (s.works m).symm.trans ((e.1 _ m).trans (t.works (Obj.trans m l))),?_⟩
  intro x _ y _ k
  have u := (s.along t l).mpr k
  exact ⟨Similar.limit e u,fun _ _ _ _ v => Similar.compare e u ((s.along t l).mpr v)⟩

theorem arc (t : SameValues Δ q b Θ b') (l : before p q) :
    Arc Δ p a q b ↔ Arc Θ p a' q b' :=
  ⟨s.transfer t l,s.symm.transfer t.symm l⟩
end SameValues

theorem same_refl (Δ : Oracle D) (p a : Obj D) : SameValues Δ p a Δ a :=
  fun _ _ _ => Iff.rfl

theorem Stable.arc (s : Stable Δ q c b) (l : before p q) :
    Arc Δ p a q c ↔ Arc Δ p a q b :=
  (same_refl _ _ _).arc s.change l

theorem Stable.along (s : Stable Δ q c b) (l : before p q) :
    Along Δ p a Δ q c p x y ↔ Along Δ p a Δ q b p x y :=
  (same_refl _ _ _).along s.change l

theorem along_compose (v : Arc Δ q b r c) (l : before p q)
    (s : Along Δ p a Δ q b p x y) (t : Along Δ q b Δ r c q y z) :
    Along Δ p a Δ r c p x z := by
  obtain ⟨i,h,A,B⟩ := s
  obtain ⟨w,C⟩ := Similar.forward v (Obj.trans h l) B
  have j : Along Δ q b Δ r c q y w := ⟨_,Obj.trans h l,B,C⟩
  have eq := (Similar.compare v j t).1.mp rfl
  exact ⟨i,h,A,eq ▸ C⟩

end GapStudy.ThreeSort.Local.Obj.BLBMS
