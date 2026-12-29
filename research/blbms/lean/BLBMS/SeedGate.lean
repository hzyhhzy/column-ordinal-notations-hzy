import BLBMS.SeedTop
/-! The two consecutive predecessor relations between successive seeds. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


namespace Seed

theorem gate (k : Nat) : (opened k).Gate (2*k) ∧
    site (opened k).a (2*k) = atCol k ∧ (cell (opened k).a (2*k)).column=(k==0) := by
  cases k with
  | zero => exact ⟨.side ⟨by decide,rfl⟩ rfl rfl,rfl,rfl⟩
  | succ k =>
    have M := (toBlank (k+1)).same
    have t := (toBlank (k+1)).right.column.bound
    have j : (opened (k+1)).tip=2*(k+1)+1 := at_succ _
    have z : 2*k+2 < (opened (k+1)).a.length := by omega
    have l : 2*(k+1)=2*k+2 := by omega
    have a := M.key.head z (tipHead (show k<k+1+1 by omega))
    have y := M.key.own t
    have u := M.key.depth t
    have w := M.key.own z
    change owner (seed (k+1+1)) _ = _ at y w
    change (cell (seed (k+1+1)) _).depth = _ at u
    rw [own (Nat.lt_of_lt_of_le t M.left) (by omega)] at y
    rw [depth (Nat.lt_of_lt_of_le t M.left)] at u
    rw [own (Nat.lt_of_lt_of_le z M.left) (by omega)] at w
    rw [l]
    refine ⟨.down a (by omega) ?_ ?_,?_,a.kind⟩
    · rw [←y]; omega
    · rw [←u]; omega
    rw [a.site_eq,←w,at_succ]; omega

theorem fromTop (k : Nat) : Frame.Previous (opened k) (top k) (.start (opened k).tip) := by
  obtain ⟨G,H,K⟩ := gate k
  have s := (toBlank k).right
  have v := G.previous s (blank k)
  have w : (opened k).trim (.slot (2*k))=top k := by
    rw [Frame.trim,G.edge s,front,Event.base,H,Frame.closing,K]
    rfl
  rwa [w] at v

end Seed

#print axioms Seed.fromTop
end BLBMS
