import BLBMS.FirstGap
/-! No fresh star is inserted in front of the seam. All earlier
requests of its parent already have partners in the supplied prefix. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}

namespace Overlay
variable (M : Overlay a u b r l t d δ F G)
include M


theorem roots (h : l<past a r) : l ∈ heads a r := by
  have V : Within a r l := ⟨M.source.beginLt,h⟩
  have := V.depth
  have := M.source.first V.bound
  exact head_spec.mpr ⟨V,by omega⟩

theorem first_edge (s : l ∈ heads a r) :
    parent b (G (l+d))=parent a l ∧ dest b (G (l+d))=dest a l ∧ owner b (G (l+d))=G t := by
  have Z := M.source.col.head s
  have P := Z.parent_lt M.sourceForm.scope
  have U := (M.sourceForm.link Z).pastTarget
  rw [owner_equal s] at P U
  have H := M.head (Nat.le_refl _) Z
  obtain ⟨J,A,_⟩ := M.edges (Nat.le_refl _) Z
  have T := M.source.beginLt
  have Y := (M.root_heads (Nat.le_refl _) Z.bound).mpr s
  rw [M.trace.parent_head H,M.trace.goal H,M.trace.owner_head H,owner_equal Y,
    J,A,M.early P,M.early U,M.anchor.fixed (Nat.lt_trans P T),M.anchor.fixed (Nat.lt_trans U T)]
  exact ⟨rfl,rfl,rfl⟩

theorem no_gap (s : Finished a) (m : l<past a r) : fence G (l+d)=G (l+d) := by
  rcases Nat.eq_or_lt_of_le (M.trace.between (l+d)).2 with e|e
  · exact e
  have V := M.roots m
  have H := M.source.col.head V
  have Y := M.head (Nat.le_refl _) H
  have J := M.trace.head Y
  obtain ⟨P,D,O⟩ := M.first_edge V
  obtain ⟨Z,K,W,E⟩ := M.trace.gap Y e
  rw [←M.trace.owner_head Y,O] at W
  rw [←M.trace.parent_head Y,P] at E
  have S := M.trace.result
  have C := M.across.right.col
  have B := Z.at_owner S.scope
  have R := J.at_owner S.scope
  rw [W] at B; rw [O] at R
  have X := Ray.direct S.toForm Z
  rw [E,show (cell b (fence G (l+d))).star=true from K] at X
  have U := Ray.direct S.toForm J
  rw [P,D] at U
  have f := (S.monotone ⟨C,.inr B⟩ ⟨C,.inr R⟩
    ⟨(Nat.ne_of_lt (head_mem B).1).symm,.inr e⟩ X U).2 rfl
  have N := H.parent_lt s.scope
  have L := (s.link H).pastTarget
  rw [owner_equal V] at N L
  have A := s.link H
  have g := X.finish
  have z := g.mem f.1
  have d' : dest b (fence G (l+d)) < r := by
    rcases A.target.position with k|k
    · have J' := A.closed k
      rw [owner_equal V] at J'
      have T := M.across.saved.key.past_eq (Nat.lt_of_le_of_lt J' M.source.beginLt)
      have := (head_within z).2; omega
    exact Nat.lt_trans (f.2.resolve_left (A.target.lt_end (A.target.col.head k)).1) L
  have L' := Nat.lt_trans d' M.source.beginLt
  have Q := M.across.saved.symm.key.slot L' g
  have B' := s.bridge H Q (Ray.direct s.toForm H) f
  rw [owner_equal V] at B'
  obtain ⟨G',l',k'⟩ := B'
  obtain ⟨R',P',S'⟩ := M.across.prior G' l'
  have T := M.across.saved.ray s.toForm k' l'
  have EQ := S.partner_unique C R' B (S'.thenRay T) X
  exact (Nat.ne_of_lt P' EQ).elim

#print axioms Overlay.no_gap

end Overlay
end BLBMS
