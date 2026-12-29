import Compare.BandAdvance
/-! Compatible boundaries give compatible interiors even when opening a pair of stars. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

abbrev FullChart (a : Graph) (h : Nat) (K : Nat → Prop) := Chart a h a.length K

theorem Face.onChart (p : Face a h x) : FullChart a h K x := .small p p.1.bound

namespace ReadBand
variable (D : ReadBand a b h k K f a.length g)
include D

theorem rebase (v : Face a h x) (e : IsHead a x) (c : IsHead a y)
    (d : FullChart a h K y) (I : Iso a y b (g y) (TaggedBy (FullChart a h K) g))
    (A : Twin a y x) (B : Twin b (g y) (g x)) :
    Iso a x b (g x) (TaggedBy (FullChart a h K) g) := by
  have s := D.left.1.toForm
  have S := D.right.1.toForm
  have V : FullChart a h K x := v.onChart
  have C := c.ownerCol s.scope
  have E := e.ownerCol s.scope
  obtain ⟨u,t⟩ := D.rows.atCol d c
  obtain ⟨o,z⟩ := D.rows.atCol V e
  apply (((A.symm s).trans I s).trans B S).imp
  rintro i j ⟨_,⟨r,W,⟨U,rfl⟩⟩,G⟩
  change Wrap a y x r i at W
  rw [Wrap,z,t] at G
  rcases W with ⟨l,rfl⟩|⟨R,_,P,_,q⟩
  · have L := D.rows.strict U u l
    rcases G with ⟨_,rfl⟩|⟨M,_⟩
    · exact ⟨U,rfl⟩
    have := (head_mem M).1
    omega
  have Y := D.rows.mem U C R
  rcases G with ⟨l,_⟩|⟨_,_,J,_,Q⟩
  · exact (Nat.lt_asymm (head_mem Y).1 l).elim
  have M := (v.col s e D.basis.left).direct E s P
  have T : FullChart a h K i := M.onChart
  have Z := (D.ray T (E.head P) (.inr M.1.1) q).2
  exact ⟨T,D.right.1.partner_unique (D.rows.col o E) (D.rows.mem T E P) J Z Q⟩

theorem allBodies (V : FullChart a h K x) (e : IsHead a x) (p : past a x≤h ∨ h<x) :
    Iso a x b (g x) (TaggedBy (FullChart a h K) g) := by
  have s := D.left.1.toForm
  have S := D.right.1.toForm
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases p with l|l
    · have I := (D.outer_iff V).mpr (Nat.le_trans (Nat.le_of_lt (past_gt e.bound)) l)
      rw [D.useOld I]
      exact (D.previous I e l).imp fun _ _ u => ⟨.inl u.1,(D.useOld u.1).trans u.2⟩
    have t := (D.which V).resolve_left fun v => Nat.not_le_of_lt l (D.endAt v)
    by_cases m : marked a x
    · obtain ⟨c,z⟩ := s.donor e m
      obtain ⟨u,w⟩ := D.edge V t e
      have q := ih _ (s.dest_lt e) u c
      have I : past a (dest a x)≤h ∨ h<dest a x := by
        rcases Nat.lt_or_ge h (dest a x) with v|v
        · exact .inr v
        have o := t.1.parent s e D.basis.left
        left
        apply Nat.le_of_not_lt
        intro j
        rcases Nat.eq_or_lt_of_le v with rfl|g
        · exact (Nat.not_le_of_lt o.2 z)
        exact (Nat.not_le_of_lt ((show Within _ _ _ from ⟨g,j⟩).trans o).2 z)
      apply D.rebase t e c u (q I) (D.left.1.twin e m)
      rw [w]
      exact D.right.1.twin (D.rows.head V e) ((D.mark V t).mp m)
    exact D.basis.subpair s S (t.clear m) e m (fun _ _ _ => rfl)
      (fun _ J _ => .core J) (fun _ _ u _ => ⟨.inl u.1,(D.useOld u.1).trans u.2⟩)

end ReadBand
end BLBMS
