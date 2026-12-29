import Compare.PartnerRange
/-! Extend the pairing without changing any known value. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}


theorem Chart.advance (u : Chart a h n K x) : Chart a h (n+1) K x := by
  rcases u with u|u|⟨u,t⟩
  · exact .inl u
  · exact .core u
  exact .small u (by omega)

theorem Chart.prev (u : Chart a h (n+1) K x) : Chart a h n K x ∨ Face a h x ∧ x=n := by
  rcases u with u|u|⟨u,t⟩
  · exact .inl (.inl u)
  · exact .inl (.core u)
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|t
  · exact .inr ⟨u,rfl⟩
  exact .inl (.small u t)

namespace ReadBand
variable (D : ReadBand a b h k K f x g)
include D

theorem skip (e : Face a h x → Core a h x) : ReadBand a b h k K f (x+1) g := by
  have p {i} (v : Chart a h (x+1) K i) : Chart a h x K i := by
    rcases v.prev with u|⟨u,rfl⟩
    · exact u
    exact .core (e u)
  have t : Chart a h (x+1) K=Chart a h x K :=
    funext fun _ => propext ⟨p,Chart.advance⟩
  refine ⟨D.toBorderTable,D.useOld,D.basis,?_,fun _ u => D.image (p u),
    fun _ u => D.mark (p u),fun _ u => D.depth (p u),?_⟩
  · rw [t];exact D.rows
  intro i u q H
  obtain ⟨r,m⟩ := D.edge (p u) q H
  exact ⟨r.advance,m⟩

theorem insert (A : HiddenAt a h x) (H : FitsGap a b h k x K g w) :
    ∃ g', ReadBand a b h k K f (x+1) g' := by
  let g' (i : Nat) := if i=x then w else g i
  have keep {i} (u : Chart a h x K i) : g' i=g i :=
    if_neg fun (e : i=x) => D.unknown A (e ▸ u)
  have now : g' x=w := if_pos rfl
  have C := D.rows.col (.core A.earlier) A.col
  have E := C.head H.head
  have Z : owner b (g' x)=g' (owner a x) := by
    rw [now,keep (.core A.earlier),owner_equal H.head]
  refine ⟨g',D.toBorderTable,fun _ u => (keep (.inl u)).trans (D.useOld u),
    {D.basis.update (fun _ p => keep (.core p)) (fun _ _ u =>
      (keep (.inl u.1)).trans ((D.useOld u.1).trans u.2)) with
      outer := fun _ u e l => by rw [keep (.core u)];exact D.basis.outer u e l},
    ⟨D.left,D.right,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro i j u v l
    rcases u.prev with p|⟨_,rfl⟩ <;> rcases v.prev with q|⟨_,rfl⟩
    · rw [keep p,keep q];exact D.rows.strict p q l
    · rw [keep p,now];exact H.left p l
    · rw [keep q,now];exact H.right q l
    omega
  · intro i u J
    rcases u.prev with p|⟨_,rfl⟩
    · rw [keep p];exact D.rows.col p J
    exact (A.head.not_col J).elim
  · intro i u J
    rcases u.prev with p|⟨_,rfl⟩
    · rw [keep p];exact D.rows.head p J
    rwa [now]
  · intro i u J
    rcases u.prev with p|⟨_,rfl⟩
    · obtain ⟨v,e⟩ := D.rows.atCol p J
      rw [keep p,keep v];exact ⟨v.advance,e⟩
    exact ⟨.core A.earlier,Z⟩
  · intro i u t
    rcases u.prev with p|⟨_,rfl⟩
    · rw [keep p];exact D.image p t
    rw [now];exact H.face
  · intro i u t
    rcases u.prev with p|⟨_,rfl⟩
    · rw [keep p];exact D.mark p t
    rw [now];exact ⟨fun _ => H.star,fun _ => A.mark⟩
  · intro i u t
    rcases u.prev with p|⟨_,rfl⟩
    · rw [keep p];exact D.depth p t
    rw [now]
    have := (head_mem H.head).2.2
    have := (head_mem A.atHead).2.2
    have := D.basis.depth A.earlier
    omega
  intro i u t J
  rcases u.prev with p|⟨_,rfl⟩
  · obtain ⟨v,e⟩ := D.edge p t J
    rw [keep p,keep v];exact ⟨v.advance,e⟩
  rw [now,keep H.old]
  exact ⟨H.old.advance,H.link.symm⟩

end ReadBand

theorem Bundle.fill (D : Bundle a b h k K f) (n : Nat) : ∃ g, ReadBand a b h k K f n g := by
  induction n with
  | zero => exact D.init
  | succ n ih =>
    obtain ⟨g,E⟩ := ih
    by_cases t : Face a h n → Core a h n
    · exact ⟨_,E.skip t⟩
    have A : HiddenAt a h n :=
      ⟨D.left.1.toCoherent,E.basis.left,Classical.byContradiction fun p => t fun q => (p q).elim,
        fun v => t fun _ => v⟩
    obtain ⟨w,W⟩ := E.restore A
    exact E.insert A W

#print axioms Bundle.fill
end BLBMS
