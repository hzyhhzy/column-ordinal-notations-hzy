import BLBMS.Pasted
namespace BLBMS.Need
set_option autoImplicit false

variable {a : Graph} {i x : Nat} (p : Need a i)
include p

theorem oldDonor :
    Iso (fillData a i).source (scan a i) (fillData a i).staged (scan a i) (IsMap id) := by
  have u := p.source_same
  have j := Nat.lt_of_le_of_lt p.frozen (p.head.attached p.scope).1
  have s := p.staged_same.down (Nat.le_of_lt j)
  have l := u.key.head (past_gt p.donor_head.bound) p.donor_head
  exact ((u.symm.trans s).whole p.source_done.toCoherent p.stage_coherent l
    (Nat.le_trans (past_le _ _) (Nat.le_of_eq p.source_len))
    (Nat.le_of_eq (p.staged_same.key.past_eq j).symm)).skeleton.simple

theorem newborn : Twin (fillData a i).staged (scan a i) i := by
  have h := p.donor_head
  have j := past_gt h.bound
  have H := p.source_same.key.head j h
  have K := p.paste
  have V := K.isometry (Nat.le_refl _) H
  have C := p.stage_win.head (Nat.lt_succ_self _) p.head
  have E := K.lateEq (Nat.le_refl _)
  rw [p.step_eq] at E
  rw [E] at V
  apply ((p.oldDonor.symm K.sourceForm).trans V K.sourceForm).limit p.stage_coherent.toForm
  rintro x y L X ⟨z,R,_,rfl⟩
  change z = x at R
  subst z
  have O : owner (fillData a i).staged (scan a i) = parent a i :=
    (p.staged_same.key.own p.lt).symm.trans (owner_equal p.mem)
  have B : owner (fillData a i).staged i = owner a i := (p.stage_win.own (Nat.lt_succ_self _)).symm
  rw [Wrap,O,B]
  rw [O] at X
  rcases X with u|u
  · exact .inl ⟨u,(K.early u).symm⟩
  rcases Nat.eq_or_lt_of_le L with rfl|l
  · rw [E]
    have A := C.at_owner p.stage_coherent.scope
    rw [B] at A
    refine .inr ⟨u,Nat.le_refl _,A,Nat.le_refl _,?_⟩
    have g := Ray.direct p.stage_coherent.toForm C
    rw [←p.stage_win.root (Nat.lt_succ_self _),p.stage_dest,
      show (cell (fillData a i).staged i).star = true from p.stage_star] at g
    exact g
  obtain ⟨t,e,m⟩ := p.stage_bridge ((K.old.key.mem l).mpr u) l
  exact .inr ⟨u,L,t,Nat.le_of_lt e,m⟩

end BLBMS.Need
