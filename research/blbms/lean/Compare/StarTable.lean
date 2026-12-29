import Compare.StarRows
/-! The all-star path supplies the full boundary for reading its nested columns. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace StarRows
variable (T : StarRows a h k)
include T

theorem sorted (u : Rim a h x) (v : Rim a h y) (l : x<y) :
    rebase a h k x<rebase a h k y := by
  have r := T.before
  rcases v with p|⟨q,p⟩
  · rw [early (Nat.lt_of_lt_of_le l p)]
    rcases Nat.eq_or_lt_of_le p with e|e
    · rw [e,root];omega
    rw [early e];exact l
  obtain ⟨w,_,g⟩ := T.mapped q p
  rcases u with o|⟨m,o⟩
  · have := (head_mem w).1
    rcases Nat.eq_or_lt_of_le o with e|e
    · rw [e,root];omega
    rw [early e];omega
  obtain ⟨z,_,v⟩ := T.mapped m o
  exact (T.ok.1.prior_iff (T.top.ownerCol T.ok.1.scope) z w v g).mpr
    ⟨Nat.ne_of_gt (head_mem m).1,.inr l⟩

theorem rows : Rows a a (Rim a h) (rebase a h k) := by
  have S := T.ok.1.scope
  have R := T.source.ownerCol S
  have O := T.top.ownerCol S
  refine ⟨T.ok,T.ok,fun _ _ => T.sorted,?_,?_,?_⟩
  · rintro i (l|⟨m,_⟩) C
    · rcases Nat.eq_or_lt_of_le l with e|e
      · rw [e,root];exact O
      rw [early e];exact C
    exact (C.not_head (R.head m)).elim
  · rintro i (l|⟨m,l⟩) C
    · have e := Nat.lt_of_le_of_ne l fun u => C.not_col (u.symm ▸ R)
      rw [early e];exact C
    exact O.head (T.mapped m l).1
  rintro i (l|⟨m,l⟩) C
  · have e := Nat.lt_of_le_of_ne l fun u => C.not_col (u.symm ▸ R)
    have u := Nat.lt_trans (C.attached S).1 e
    rw [early e,early u]
    exact ⟨.inl (Nat.le_of_lt u),rfl⟩
  rw [owner_equal m,root]
  exact ⟨.inl (Nat.le_refl _),owner_equal (T.mapped m l).1⟩

theorem follow (v : Rim a h x) (e : IsHead a x) (q : Ray a x r y true) :
    Rim a h y ∧ Ray a (rebase a h k x) (rebase a h k r) (rebase a h k y) true := by
  have s := T.ok.1.toForm
  rcases v with v|⟨m,v⟩
  · have w := Nat.lt_of_le_of_ne v fun u => e.not_col (u.symm ▸ T.source.ownerCol s.scope)
    have l := Nat.lt_of_le_of_lt (q.index s) w
    have i := Nat.lt_of_le_of_lt (show r≤y by rw [←q.finish.site_eq];exact site_le _ _) l
    rw [early w,early l,early i]
    exact ⟨.inl (Nat.le_of_lt l),q⟩
  obtain ⟨P,_,Z⟩ := T.mapped m v
  by_cases g : owner a h=r
  · subst r
    have yx := (q.local_eq s ⟨T.source.ownerCol s.scope,.inr m⟩).1
    subst y
    rw [root]
    exact ⟨.inr ⟨m,v⟩,.stop ⟨T.top.ownerCol s.scope,.inr P⟩⟩
  have U := q.marked_before s e ((owner_equal m) ▸ g)
  rw [owner_equal m] at U
  have L := Nat.lt_of_lt_of_le (past_gt q.finish.bound) U
  have J := Nat.lt_of_le_of_lt (show r≤y by rw [←q.finish.site_eq];exact site_le _ _) L
  rw [early L,early J]
  exact ⟨.inl (Nat.le_of_lt L),Z.thenRay q⟩

theorem prior (v : Rim a h x) (e : IsHead a x) :
    Iso a x a (rebase a h k x) (TaggedBy (Rim a h) (rebase a h k)) := by
  have s := T.ok.1.toForm
  rcases v with v|⟨m,l⟩
  · have w := Nat.lt_of_le_of_ne v fun u => e.not_col (u.symm ▸ T.source.ownerCol s.scope)
    rw [early w]
    apply (Iso.refl e).limit s
    rintro i _ u _ rfl
    have j := Nat.lt_of_le_of_lt u w
    exact ⟨.inl (Nat.le_of_lt j),early j⟩
  obtain ⟨A,B,C⟩ := T.mapped m l
  apply (T.ok.1.chain (T.top.ownerCol s.scope |>.head A) C).imp
  intro i j q
  rw [Wrap,owner_equal A,owner_equal m] at q
  apply T.wraps
  rw [Wrap]
  exact q.imp_right fun w => ⟨w.1,Nat.le_trans w.2.1 l,w.2.2.1,
    Nat.le_trans w.2.2.2.1 B,w.2.2.2.2⟩

theorem bundle : Bundle a a h k (Rim a h) (rebase a h k) :=
  ⟨⟨T.rows,.inr ⟨T.source.at_owner T.ok.1.scope,Nat.le_refl _⟩,T.atTop,
    fun _ => Rim.low,fun _ _ _ v q m l _ => v.down T.source T.ok.1.scope q m l,
    fun _ _ _ v e _ => T.follow v e,fun _ v e _ => T.prior v e⟩,T.rowIso⟩
end StarRows
end BLBMS
