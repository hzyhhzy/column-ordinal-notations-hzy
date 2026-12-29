import Compare.Stitch
/-! A mapped rightmost route can accept an arbitrary already readable continuation, at its precise physical depth. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


variable {c l δ e : Nat} {f : Nat → Nat}

theorem Ribbon.plug (u : Ribbon a t c k X) (s : inScope a)
    (D : Delivery a b l δ f (shiftVal p q)) (v : ∀ ⦃x⦄, l≤x → f x=x+e)
    (L : l≤c) (z : PickCols b ((cell a t).depth+δ) (f t) B.cols) :
    PickCols b ((cell a c).depth+δ) (f c) (replaceAt p q B k (.node X)).cols := by
  induction u with
  | stop => rwa [stitch_stop]
  | @side c k Q X C w h H ih =>
    rw [stitch_side _ _ _ _ _ H.ne]
    refine .cons (D.col L C) (D.depth L C.bound) (D.line w L L C) ?_
    rw [D.past L C H.first,←h]
    exact ih (L.trans (past_gt C.bound).le)
  | @inner c x r k U X C m h w d H ih =>
    rw [stitch_inner]
    have y := (head_mem m).1
    have g := L.trans y.le
    have F := C.head m
    have E := w.ship D v C (fun _ => D.mem L C)
    have P : Strip b (f c) (f c+1) (f x) (Tree.mapCol (shiftVal p q) U) := by
      rw [v L] at E
      rw [v L,v g,Nat.add_right_comm c e 1]
      exact E (Nat.le.step L)
    refine .cons (D.col L C) (D.depth L C.bound) ?_ .nil
    refine P.chain (Nat.lt_succ_self _) (D.mem L C m) le_rfl (D.lt L y)
      (D.gets g F (h ▸ Decodes.direct s F)) ?_
    unfold BodyPick
    rw [D.depth g F.bound,Nat.add_right_comm,←d,←D.nested g H.first]
    exact ih (Nat.le.step g)

theorem same_all (v : Same a b a.length) (s : Form a) : Delivery a b 0 0 id id := by
  refine ⟨fun _ _ w => v.key.col w.bound w,fun _ _ l => (v.key.depth l).symm,
     fun _ _ _ => rfl,fun _ _ _ C => (v.key.past_eq C.bound).symm,
     fun _ _ _ _ m => (v.key.mem (head_within m).bound).mp m,
     fun _ _ _ z => z,?_⟩
  intro x p _ e g
  exact v.keeps s |>.gets e (past_le _ _) g

theorem Ribbon.unshifted (u : Ribbon a t c k X) (s : Form a) (v : Same a b a.length)
    (z : PickCols b (cell a t).depth t B.cols) :
    PickCols b (cell a c).depth c (replaceAt 0 0 B k (.node X)).cols := by
  have D : Delivery a b 0 0 id (shiftVal 0 0) := by
    have h : shiftVal 0 0=id := by funext n;simp [shiftVal]
    rw [h];exact same_all v s
  exact u.plug (e:=0) s.scope D (fun _ _ => rfl) (Nat.zero_le _) z

#print axioms Ribbon.unshifted

end ScanRead
end BLBMS
