import BLBMS.MarkedBridge
/-! The actual terminal star, with only that star removed, is the
output of a post-substitution at its original unstarred donor. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool}


variable {p q p' q' w : Frame} {e f g : Event}

namespace Donating
variable (D : Donating p m r l)
include D


theorem compare : Iso (p.block l).a l (p.dropStar m).a m (Wrap p.a l m) := by
  have V := D.ok.valid.1
  have U := left (p:=p) (l:=l)
  have H := D.left_root.good.1
  have L := U.whole V.toCoherent H.toCoherent D.source (Nat.le_refl _)
    (by rw [D.left_root.final,zone];exact Nat.le_refl _)
  have R := (unstar_clip D.endData.2.2).whole V.toCoherent D.head
    (by rw [unstar_length];exact past_le _ _) (by
      intro x g u
      have w : x≠m := Nat.ne_of_gt g.1
      unfold marked at u ⊢
      simpa only [unstar_cell _ _ g.bound,beq_eq_false_iff_ne.mpr w,Bool.not_false,
        Bool.and_true] using u)
  have T := V.chain D.head D.chain
  apply (((L.skeleton.simple.symm D.ok.form).trans T D.ok.form).trans
    R.skeleton.simple D.ok.form).imp
  rintro x y ⟨z,⟨k,g,f⟩,v⟩
  change k=x at g
  change z=y at v
  subst x; subst y; exact f

theorem cargo :
    ∃ F, CargoMap (p.block l).a (p.dropStar m).a r l p.tip m F ∧
      ∀ ⦃x⦄, x∈heads p.a r → x<l → Ray p.a (F x) r x true := by
  obtain ⟨G,P⟩ := D.compare
  let F := sendTo p.a r l p.tip m G
  have R : Same p.a (p.dropStar m).a m := unstar_same D.head.bound
  have e : r ∈ visible (p.dropStar m).a p.tip := by rw [←R.key.vis D.lt];exact D.earlier
  refine ⟨F,⟨D.bridge G,D.left_root,D.right_root,.inr e,D.point G,P.update ?_ (fun _ _ => D.mapped G)⟩,?_⟩
  · intro x u
    have K := (u.region D.left_root.good.1.toForm).1
    have g := Nat.lt_trans (head_mem D.oldmem).1 K
    simp [F,sendTo,Nat.not_lt_of_ge (Nat.le_of_lt g),Nat.not_lt_of_ge (Nat.le_of_lt K),
      Nat.ne_of_gt g,Nat.ne_of_gt K]
  intro x k w
  unfold F
  rw [match_point _ k w]
  exact (D.old k w).2.2

theorem post_trial :
    ∃ F, Weld (p.block l) (p.bareAt m) (p.dropStar m) l r l p.tip m
      (Cargo (p.block l).a l) (Cargo (p.dropStar m).a m) F true ∧
      ∀ ⦃x⦄, x∈heads p.a r → x<l → Ray p.a (F x) r x true := by
  obtain ⟨F,H,E⟩ := D.cargo
  have V := H.deliver (Nat.le_of_lt D.size) D.bare.1.valid
  have W : p.block l=⟨(p.block l).a,r,false⟩ := by rw [←D.row]; rfl
  refine ⟨F,?_,E⟩
  rw [W]; exact V

#print axioms Donating.post_trial

end Donating
end BLBMS
