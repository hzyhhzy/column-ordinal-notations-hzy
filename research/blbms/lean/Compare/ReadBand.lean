import Compare.Hidden
/-! An initial part of the exposed face with all core anchors marked in advance. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

def Chart (a : Graph) (h n : Nat) (K : Nat → Prop) (x : Nat) :=
  K x ∨ Core a h x ∨ Face a h x ∧ x<n

theorem Chart.core (p : Core a h x) : Chart a h n K x := .inr (.inl p)
theorem Chart.small (p : Face a h x) (l : x<n) : Chart a h n K x := .inr (.inr ⟨p,l⟩)

structure ReadBand (a b : Graph) (h k : Nat) (K : Nat → Prop) (f : Nat → Nat)
    (n : Nat) (g : Nat → Nat) : Prop extends BorderTable a b h k K f where
  useOld : ∀ ⦃x⦄, K x → g x=f x
  basis : Parallel a h b k g (TaggedBy K f)
  rows : Rows a b (Chart a h n K) g
  image : ∀ ⦃x⦄, Chart a h n K x → Face a h x → Face b k (g x)
  mark : ∀ ⦃x⦄, Chart a h n K x → Face a h x → (marked a x ↔ marked b (g x))
  depth : ∀ ⦃x⦄, Chart a h n K x → Face a h x →
    (cell a x).depth+(cell b k).depth = (cell b (g x)).depth+(cell a h).depth
  edge : ∀ ⦃x⦄, Chart a h n K x → Face a h x → IsHead a x →
    Chart a h n K (dest a x) ∧ g (dest a x)=dest b (g x)

namespace ReadBand
variable (D : ReadBand a b h k K f n g)
include D

theorem which (u : Chart a h n K x) : K x ∨ Face a h x := by
  rcases u with u|u|u
  · exact .inl u
  · exact .inr (u.face D.left.1.toForm)
  exact .inr u.1

theorem outer_iff (u : Chart a h n K x) : K x ↔ x≤h := by
  refine ⟨fun w => D.endAt w,fun e => ?_⟩
  exact (D.which u).resolve_right fun w => Nat.not_le_of_lt w.1.1 e

theorem endEq : g h=k := (D.useOld D.last).trans D.point

theorem ray (U : Chart a h n K x) (E : IsHead a x) (closed : past a x ≤ h ∨ h<x)
    (q : Ray a x r y true) :
    Chart a h n K y ∧ Ray b (g x) (g r) (g y) true := by
  have s := D.left.1.toForm
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases closed with l|l
    · have w := (D.outer_iff U).mpr (Nat.le_trans (Nat.le_of_lt (past_gt E.bound)) l)
      obtain ⟨H,V⟩ := D.follow w E l q
      have R := (D.toRows.slot H q.finish).1
      rw [D.useOld w,D.useOld H,D.useOld R]
      exact ⟨.inl H,V⟩
    have p := (D.which U).resolve_left fun u => Nat.not_le_of_lt l (D.endAt u)
    by_cases j : site a x = r
    · have t : Slot a r x := by rw [←j,E.site_eq];exact E.slot s.scope
      have := (q.local_eq s t).1
      subst y
      exact ⟨U,.stop (D.rows.slot U t).2⟩
    obtain ⟨_,v,z⟩ := q.strong j
    obtain ⟨H,Z⟩ := D.edge U p E
    obtain ⟨T,Q⟩ := s.donor E v
    have L : past a (dest a x) ≤ h ∨ h < dest a x := by
      rcases Nat.lt_or_ge h (dest a x) with a|a
      · exact .inr a
      left
      apply Nat.le_of_not_lt
      intro g
      rcases Nat.eq_or_lt_of_le a with e|e
      · have := (p.1.parent s E D.basis.left).2
        rw [e] at Q
        omega
      have W : Within _ (dest _ x) h := ⟨e,g⟩
      exact Nat.not_le_of_lt (W.trans (p.1.parent s E D.basis.left)).2 Q
    obtain ⟨J,B⟩ := ih _ (s.dest_lt E) H T L z
    rw [Z] at B
    exact ⟨J,.hop_star (D.rows.head U E) ((D.mark U p).mp v) B⟩

end ReadBand
end BLBMS
