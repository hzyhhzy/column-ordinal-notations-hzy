import Compare.ReadLift
/-! The boundary of a star path consists of the unchanged earlier part and the partners at the donor column. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


def Rim (a : Graph) (h x : Nat) :=
  x≤owner a h ∨ x∈heads a (owner a h) ∧ x≤h

structure StarRows (a : Graph) (h k : Nat) : Prop where
  ok : Healthy a
  top : IsHead a k
  via : Ray a k (owner a h) h true

def rebase (a : Graph) (h k x : Nat) :=
  if x<owner a h then x
  else if x=owner a h then owner a k
  else if x=h then k
  else matchAt a (owner a h) (owner a k) k x

theorem Rim.low (m : Rim a h x) : x≤h := m.elim (fun w => Nat.le_trans w (owner_le _ _)) And.right

theorem Rim.down (v : Rim a h i) (C : IsHead a h) (s : inScope a) (W : Slot a r i)
    (m : j∈heads a r) (l : j≤h) : Rim a h j := by
  have u : r≤owner a h := by
    rcases v with v|⟨v,_⟩
    · rw [←W.site_eq];exact Nat.le_trans (site_le _ _) v
    exact Nat.le_of_eq (W.unique ⟨C.ownerCol s,.inr v⟩)
  rcases Nat.eq_or_lt_of_le u with rfl|t
  · exact .inr ⟨m,l⟩
  left;apply Nat.le_of_not_lt
  intro w
  have := ((C.attached s).right w l).depth
  have := ((head_within m).right t (Nat.le_of_lt w)).depth
  have := (head_mem m).2.2
  omega

namespace StarRows
variable (T : StarRows a h k)
include T

theorem source : IsHead a h := T.via.targetHead T.ok.1.toForm T.top
theorem before : owner a h ≤ owner a k := by
  have q := T.via.origin T.ok.1.toForm
  rw [T.top.site_eq] at q
  rcases q with q|q
  · exact Nat.le_of_eq q.1.symm
  exact Nat.le_of_lt (visible_mem.mp q).1

omit T in theorem early (v : x<owner a h) : rebase a h k x=x := if_pos v
omit T in theorem root : rebase a h k (owner a h)=owner a k := by simp [rebase]

theorem atTop : rebase a h k h=k := by
  have z := (T.source.attached T.ok.1.scope).1
  simp [rebase,Nat.not_lt_of_ge (Nat.le_of_lt z),Nat.ne_of_gt z]

theorem mapped (e : x∈heads a (owner a h)) (l : x≤h) :
    rebase a h k x∈heads a (owner a k) ∧
    rebase a h k x≤k ∧ Ray a (rebase a h k x) (owner a h) x true := by
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · rw [T.atTop]; exact ⟨T.top.at_owner T.ok.1.scope,Nat.le_refl _,T.via⟩
  have v := (head_mem e).1
  have m := T.ok.2.bridge T.top ⟨T.source.ownerCol T.ok.1.scope,.inr e⟩ T.via
    ⟨Nat.ne_of_gt v,.inr l⟩
  simp only [rebase,Nat.not_lt_of_ge (Nat.le_of_lt v),Nat.ne_of_gt v,Nat.ne_of_lt l,if_false]
  exact ⟨m.1,Nat.le_of_lt m.2.1,m.2.2⟩

theorem wraps (w : Wrap a h k x y) : TaggedBy (Rim a h) (rebase a h k) x y := by
  rcases w with ⟨v,rfl⟩|⟨s,l,u,_,R⟩
  · exact ⟨.inl (Nat.le_of_lt v),early v⟩
  obtain ⟨m,_,Y⟩ := T.mapped s l
  exact ⟨.inr ⟨s,l⟩,T.ok.1.partner_unique (T.top.ownerCol T.ok.1.scope) m u Y R⟩

theorem rowIso : Iso a h a k (TaggedBy (Rim a h) (rebase a h k)) :=
  (T.ok.1.chain T.top T.via).imp fun _ _ => T.wraps

end StarRows
end BLBMS
