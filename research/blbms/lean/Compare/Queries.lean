import Compare.Align
/-! Exact conversion between prefix tests and the path used in the literal-cap repair theorem. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}

theorem Align.way (a : Align E C D) (w : FiniteQ W)
    (h : Scan.Path E (activeKeys_D7 E C) C W x y) : Way D W x y := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨T,l,v⟩ := e
    obtain ⟨m,u⟩ := (ColAddr.resolve_spec _ _ _ _).1 l
    rw [a m w,u] at v
    exact ih.join (.one (answer_allows v w.1))

theorem Align.exactPath (a : Align E C D) (w : FiniteQ W) (S : Secure D (C.num 0))
    (l : x<C.num 0) (h : Relation.ReflTransGen (Hit D W) x y) :
    Scan.Path E (activeKeys_D7 E C) C W x y ∧ y<C.num 0 := by
  induction h with
  | refl => exact ⟨.refl,l⟩
  | @tail b p _ g ih =>
    obtain ⟨T,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 C b).2
      ⟨Nat.zero_le _,ih.2⟩)
    obtain ⟨m,u⟩ := (ColAddr.resolve_spec _ _ _ _).1 r
    exact ⟨ih.1.tail ⟨T,r,by rw [a m w,u];exact g.answer_eq w.1⟩,(S.lower ih.2 g.allows).trans ih.2⟩

theorem Align.path (a : Align E C D) (w : FiniteQ W) (S : Secure D (C.num 0))
    (l : x<C.num 0) (h : Way D W x y) : Scan.Path E (activeKeys_D7 E C) C W x y :=
  (a.exactPath w S l (h.exactPath S l)).1

theorem prev_eq (e : E.colAt C=some (U++V)) :
    cutStart E C U.length=prev (C.num 0) U := by
  induction U using List.reverseRecOn with
  | nil => simp [cutStart]
  | append_singleton U a _ =>
    rcases a with ⟨p,H⟩
    simp [cutStart,parents,e]

theorem mass_eq (e : E.colAt C=some (U++V)) :
    cutQuery (actualKeys E C) U.length=mass (C.num 0) U := by
  change cutQuery (keys (C.num 0) ((E.colAt C).getD [])) _ = _
  rw [←mass_cut,e,Option.getD_some,List.take_left]

theorem at_entry (e : E.colAt C=some (U++(p,H)::V)) :
    E.entryAt ⟨C,U.length⟩=some (p,H) := by simp [Tree.entryAt,e]

theorem Align.pass (a : Align E C D) (g : InL E)
    (e : E.colAt C=some (U++(p,H)::V)) : Pass D (C.num 0) U p := by
  have m := (Tree.mem_colAddrs_iff E C).2 (by simp [e])
  have r := aAt_active_of_inL_G3 g m U.length p (by simp [parents,e])
  rw [activeKeys_self_G3,mass_eq e,prev_eq e] at r
  exact ⟨parent_lt_num_of_condV g.1 (at_entry e),a.way finite_mass r⟩

theorem Align.cap (a : Align E C D) (e : E.colAt C=some (U++V))
    (S : Secure D (C.num 0)) (l : InL E) (g : Pass D (C.num 0) U p) :
    Scan.Path E (activeKeys_D7 E C) C (cutQuery (actualKeys E C) U.length)
      (cutStart E C U.length) p := by
  have h := cutStart_lt l.1 ((Tree.mem_colAddrs_iff E C).2 (by simp [e]))
    (k:=U.length) (by simp [parents,e]) ((Nat.zero_le _).trans_lt g.1)
  rw [prev_eq e] at h
  rw [mass_eq e,prev_eq e]
  exact a.path finite_mass S h g.2

#print axioms Align.cap
#print axioms Align.pass

end ScanRead
end BLBMS
