import Compare.DirectRows
/-! An address translation on the inherited visible stack. Labels above the current row shift uniformly. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


structure Acts (a b : Graph) (t : Nat) (K : Nat → Prop) (f σ : Nat → Nat) : Prop where
  future : ∀ ⦃n⦄, height a t ≤ n → σ (n+1)=σ n+1
  here : σ (height a t)=height b (f t)
  earlier : ∀ ⦃r⦄, r ∈ visible a t → K r ∧ σ (height a r)=height b (f r)

variable {σ : Nat → Nat}

theorem Acts.step (S : Acts a b t K f σ) (U : Appends a t r) (V : Appends b (g t) (g r))
    (u : K t) (m : ∀ ⦃i⦄, K i → L i ∧ g i=f i) : Acts a b r L g σ := by
  refine ⟨fun i v => S.future (by rw [U.succ] at v;omega),?_,?_⟩
  · rw [U.succ,V.succ,S.future (Nat.le_refl _),S.here,(m u).2]
  intro x v
  unfold Appends at U
  rw [U,List.mem_append,List.mem_singleton] at v
  rcases v with v|rfl
  · obtain ⟨a,e⟩ := S.earlier v
    rw [(m a).2];exact ⟨(m a).1,e⟩
  rw [(m u).2]
  exact ⟨(m u).1,S.here⟩

namespace ReadBand
variable (D : ReadBand a b h k K f a.length g)
include D

theorem firstActs (u : Subrow a h (h+1)) (F : Acts a b (owner a h) K f σ) :
    Acts a b (h+1) (FullChart a h K) g σ := by
  have s := D.left.1.toForm
  have S := D.right.1.toForm
  have c := D.basis.subrow s S u
  have v := D.basis.first_row s S u
  have e := D.basis.left
  have p := D.rows.atCol (.inl D.last) e
  have A := Appends.first s.scope e u.col u.depth
  have B : Appends b (g (owner a h)) (g (h+1)) := by
    rw [←p.2,D.endEq,v]
    rw [v] at c
    exact Appends.first S.scope D.basis.right c.col c.depth
  exact F.step A B (D.atCol D.last e).1 fun _ w => ⟨.inl w,D.useOld w⟩

theorem nextActs (U : Subrow a h t) (V : Subrow a h (past a t))
    (F : Acts a b t (FullChart a h K) g σ) :
    Acts a b (past a t) (FullChart a h K) g σ := by
  have s := D.left.1.toForm
  have S := D.right.1.toForm
  have u := D.basis.subrow s S U
  have v := D.basis.subrow s S V
  exact F.step (Appends.side U.col V.col rfl (U.depth.trans V.depth.symm))
    (Appends.side u.col v.col (D.basis.next_row s S U V).symm (u.depth.trans v.depth.symm))
    U.face.onChart (fun _ w => ⟨w,rfl⟩)

theorem translates (V : Face a h t) (C : IsCol a t)
    (F : Acts a b t (FullChart a h K) g σ) (M : x ∈ heads a t)
    (P : Decodes a x p) : Decodes b (g x) (σ p) := by
  have s := D.left.1.toForm
  have E := C.head M
  have A := V.direct C s M
  obtain ⟨u,v⟩ := D.edge A.onChart A E
  have B := (D.rows.slot u (s.link E).target).2
  rw [v] at B
  have T := (D.right.1.link (D.rows.head A.onChart E)).target.unique B
  obtain ⟨r,rfl,e⟩ := P
  have l := (root_address s.scope E.bound E.kind).1
  rw [owner_equal M] at l
  rcases e with rfl|⟨r,y,Y⟩
  · exact ⟨_,(F.earlier l).2.symm,.inl T⟩
  have G := (Y.origin s).resolve_left fun q => by
    rw [E.site_eq] at q
    have := E.parent_lt s.scope
    omega
  rw [E.site_eq,owner_equal M] at G
  exact ⟨_,(F.earlier G).2.symm,.inr ⟨T.symm ▸ D.rows.strict (F.earlier G).1
    (F.earlier l).1 r,_,(D.ray A.onChart E (.inr A.1.1) Y).2⟩⟩

omit D in
theorem subActs (M : x ∈ heads a t)
    (F : Acts a b t (FullChart a h K) g σ) :
    Acts a b (owner a x) (Through a h x K) g σ := by
  rw [owner_equal M]
  refine ⟨F.future,F.here,?_⟩
  intro i v
  exact ⟨⟨(F.earlier v).1,Nat.le_of_lt (Nat.lt_trans (visible_mem.mp v).1 (head_mem M).1)⟩,
    (F.earlier v).2⟩

end ReadBand
end BLBMS
