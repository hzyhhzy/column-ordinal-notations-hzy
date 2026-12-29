import BLBMS.Donate
/-! The all-star chain fixes the partners on the external boundary.
The root itself matches the unstarred copy, not a fresh partner. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool}


variable {p q p' q' w : Frame} {e f g : Event}


def sendTo (a : Graph) (r l t m : Nat) (F : Nat → Nat) (x : Nat) :=
  if x<r then x else if x=r then t else if x<l then matchAt a r t m x
    else if x=l then m else F x


namespace Donating
variable (D : Donating p m r l)
include D


theorem old (h : x∈heads p.a r) (k : x<l) :
    let y := matchAt p.a r p.tip m x
    y ∈ heads p.a p.tip ∧ y<m ∧ Ray p.a y r x true := by
  have V := D.ok.valid.2.bridge D.head ⟨D.chain.finish.col,.inr h⟩ D.chain
    ⟨(Nat.ne_of_lt (head_mem h).1).symm,.inr k⟩
  rwa [D.tgt] at V

theorem point (F : Nat → Nat) : sendTo p.a r l p.tip m F l=m := by
  have e := (head_mem D.oldmem).1
  simp [sendTo,Nat.not_lt_of_ge (Nat.le_of_lt e),Nat.ne_of_gt e]

omit D in theorem match_point (F : Nat → Nat) (h : x∈heads p.a r) (k : x<l) :
    sendTo p.a r l p.tip m F x=matchAt p.a r p.tip m x := by
  have e := (head_mem h).1
  simp [sendTo,Nat.not_lt_of_ge (Nat.le_of_lt e),Nat.ne_of_gt e,k]

theorem mapped (F : Nat → Nat) (h : Wrap p.a l m x y) :
    sendTo p.a r l p.tip m F x=y := by
  rw [Wrap,D.tgt,D.owns] at h
  rcases h with ⟨k,rfl⟩|⟨u,v,Y,_,q⟩
  · simp [sendTo,k]
  rcases Nat.eq_or_lt_of_le v with rfl|v
  · rw [D.point]; exact D.ok.valid.1.partner_unique D.ok.column D.endData.1 Y D.chain q
  obtain ⟨T,_,C⟩ := D.old u v
  rw [match_point (m:=m) F u v]; exact D.ok.valid.1.partner_unique D.ok.column T Y C q

theorem bridge (F : Nat → Nat) :
    Bridge (p.block l).a (p.dropStar m).a r l p.tip m (sendTo p.a r l p.tip m F) := by
  have L := (left (p:=p) (l:=l)).down (Nat.le_of_lt (past_gt D.source.bound))
  have R : Same p.a (p.dropStar m).a m := unstar_same D.head.bound
  have C := D.ok.valid.1.toCoherent
  refine ⟨D.left_root.opening,D.right_root.opening,L.symm.trans (R.down (Nat.le_of_lt D.size)),
    Nat.le_of_lt (visible_mem.mp D.earlier).1,fun _ g => if_pos g,by simp [sendTo],?_,?_⟩
  · intro x v e
    have N := (L.key.mem e).mpr v
    obtain ⟨Y,W,q⟩ := D.old N e
    rw [match_point (m:=m) _ N e]
    exact ⟨(R.key.mem W).mp Y,W,R.ray D.ok.form q W⟩
  intro x y v g e w
  have H := Nat.lt_trans e w
  have X := (L.key.mem H).mpr v
  have Y := (L.key.mem w).mpr g
  obtain ⟨U,_,A⟩ := D.old X H
  obtain ⟨V,_,B⟩ := D.old Y w
  rw [match_point (m:=m) _ X H,match_point (m:=m) _ Y w]
  exact (C.prior_iff D.ok.column U V A B).mpr ⟨(Nat.ne_of_lt (head_mem X).1).symm,.inr e⟩

end Donating
end BLBMS
