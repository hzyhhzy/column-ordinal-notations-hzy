import Compare.ReadBand
/-! Start a reading with its boundary and core. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}


theorem Chart.zero : Chart a h 0 K x ↔ K x ∨ Core a h x := by simp [Chart]

namespace Bundle
variable (D : Bundle a b h k K f)
include D

theorem init : ∃ g, ReadBand a b h k K f 0 g := by
  classical
  obtain ⟨j,A⟩ := D.block
  let g (x : Nat) := if K x then f x else j x
  have old {i} (v : K i) : g i=f i := if_pos v
  have new {i} (v : Core a h i) : g i=j i :=
    if_neg fun p => Nat.not_le_of_lt (v.region D.left.1.toForm).1 (D.endAt p)
  have X : Parallel a h b k g (TaggedBy K f) := by
    refine ⟨A.left,A.right,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i u;rw [new u]; exact A.image u
    · intro i u; obtain ⟨z,p,rfl⟩ := A.onto u; exact ⟨z,p,new p⟩
    · intro i j u v w;rw [new u,new v];exact A.strict u v w
    · intro i u;rw [new u];exact A.depth u
    · intro i u;rw [new u];exact A.kind u
    · intro i u;rw [new u];exact A.mark u
    · intro i u e;rw [new u];exact A.bound u e
    · intro i u e z;rw [new u,new (u.next e z)];exact A.edge u e z
    intro i u e z;rw [new u];exact A.outer u e z
  have C {i} (u : Chart a h 0 K i) (p : Face a h i) :=
    (Chart.zero.mp u).resolve_left fun v => Nat.not_le_of_lt p.1.1 (D.endAt v)
  have s := D.left.1.toForm
  have t := D.right.1.toForm
  refine ⟨g,D.toBorderTable,fun _ u => old u,X,⟨D.left,D.right,?_,?_,?_,?_⟩,
    fun _ u p => (X.image (C u p)).face t,fun _ u p => X.mark (C u p),
    fun _ u p => X.depth (C u p),?_⟩
  · intro i j u v w
    rcases Chart.zero.mp u with U|U <;> rcases Chart.zero.mp v with V|V
    · rw [old U,old V];exact D.strict U V w
    · rw [old U]; exact Nat.lt_of_le_of_lt (D.point ▸ D.toRows.le U D.last (D.endAt U))
        ((X.image V).region t).1
    · have := (U.region s).1;have := D.endAt V;omega
    exact X.strict U V w
  · intro i u E
    rcases Chart.zero.mp u with U|U
    · rw [old U]; exact D.col U E
    exact ⟨(X.image U).bound t,(X.kind U).symm.trans E.kind⟩
  · intro i u E
    rcases Chart.zero.mp u with U|U
    · rw [old U];exact D.head U E
    exact X.head t U E
  · intro i u E
    rcases Chart.zero.mp u with U|U
    · obtain ⟨o,m⟩ := D.atCol U E
      rw [old U,old o]
      exact ⟨.inl o,m⟩
    exact ⟨.core (U.column s E X.left),X.owner_eq s t U E⟩
  intro i u p E
  have U := C u p
  rcases Nat.lt_or_ge h (dest a i) with l|l
  · exact ⟨.core (U.next E l),X.edge U E l⟩
  obtain ⟨o,d⟩ := X.outer U E l
  exact ⟨.inl o,(old o).trans d⟩

end Bundle
end BLBMS
