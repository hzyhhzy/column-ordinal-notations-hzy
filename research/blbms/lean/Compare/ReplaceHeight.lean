import Compare.Located
/-! The replacement lemma and its strict refinement for a leftmost selection. No assumption on cursor positions enters the proof. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


theorem Located.source (u : Located a E D r V q J) (e : InL E)
    (l : height a r<height a t) (z : (D (height a r)).1=V++(q,J)::F)
    (c : SameLow D A (height a t)) (s : Secure A (height a t)) (w : p<height a t)
    (g : Leads D p (height a r) (key (height a r) J)) (Q : Column) :
    LegalCols (push A (height a t) Q (some p)) (height a t+1) (some (height a t))
      (reparent (height a r) (height a t) J).cols := by
  obtain ⟨G,b,h⟩ := u
  obtain ⟨C,X,j,d,f⟩ := h.origin
  have T : Resident G A (height a r) V q J :=
    ⟨fun x m => (b _ m).symm.trans (c _ (m.trans l)),⟨F,(congrArg Prod.fst (c _ l)).symm.trans z⟩⟩
  have R : Leads A p (height a r) (key (height a r) J) := by
    intro W i k
    exact (g i k).same (D:=D) (by
      intro x y
      have e := s y
      rw [←c _ y] at e
      exact ⟨e.1.same s y.le (c.symm.short y.le),
        fun _ z => (e.2 z).same e.1 s y.le (c.symm.short y.le)⟩) w c
  rw [←j] at T R l ⊢
  exact T.install e d f l s w R Q

theorem Located.replace (M : Located a E D t U p H) (g : InL E) (S : Healthy a)
    (N : Located a E D r V q J) (z : (D (height a r)).1=V++(q,J)::F)
    (v : r∈visible a t) (w : height a r≤p) (m : x∈heads a t)
    (l : lastIx a t U<x) (b : x ≤ index a t U p H) (f : Ray a x r (index a r V q J) true)
    (paths : Leads D p (height a r) (key (height a r) J)) :
    key (height a r) J≤key (height a t) H ∧
    (x < index a t U p H → key (height a r) J<key (height a t) H) := by
  obtain ⟨A,c,y⟩ := M
  have n := N.chosen
  have R : Seen a t (height a r) r := ⟨v,rfl⟩
  obtain ⟨i,h⟩ := seen_of_lt y.test.1
  obtain ⟨j,_,d,_⟩ := split_star S.1.toCoherent y.col h R w m y.chosen.mem b y.chosen.addr f
  have P := decodes_star S.1.toForm y.col h m d
  have a' : StarRows a (index a r V q J) x := ⟨S,y.col.head m,by rw [owner_equal n.mem];exact f⟩
  have k := a'.lift n.body
  rw [owner_equal n.mem,owner_equal m] at k
  let L := reparent (height a r) (height a t) J
  have B : Fits a t (lastIx a t U) p L x := ⟨m,l,P,k⟩
  have V' : height a r<height a t := visible_lt v
  have eq : key (height a t) L=key (height a r) J := congrArg (fun z : Key => (z : WithTop Key))
    (relKey_reparent V'.le J)
  have nlt : ¬ H<L := by
    intro e
    have h := y.closed B e (N.source g V' z c y.safe y.test.1 paths U)
    exact h (f.strong (by rw [(y.col.head m).site_eq,owner_equal m]; exact R.pos.ne')).2.1
  rw [←eq]
  rcases lt_or_eq_of_le (le_of_not_gt nlt) with r|r
  · have h : key (height a t) L<key (height a t) H :=
      WithTop.coe_lt_coe.mpr ((relKey_lt_iff _ _ _).2 r)
    exact ⟨h.le,fun _ => h⟩
  rw [r] at B ⊢
  exact ⟨le_rfl,fun u => (not_lt.mpr B.earliest u).elim⟩

#print axioms Located.replace

end ScanRead
end BLBMS
