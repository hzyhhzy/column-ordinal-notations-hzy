import BLBMS.Reflect
/-! Every retained all-star partner of a retained suffix request
has a counterpart, even across the supply boundary. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


namespace Stitch
variable (S : Stitch a b r l t m K L F c)
include S


theorem member (u : Stayed r l a K i) (v : K x) (g : IsCol a i)
    (s : F x ∈ heads b (F i)) : x ∈ heads a i := by
  have D := (S.keeps_col u g).head s
  have H : IsHead a x := ⟨S.src.bound v,(S.kind v).trans D.kind⟩
  obtain ⟨A,E⟩ := S.owner_follows v H
  have I := S.inject A u (E.symm.trans (owner_equal s))
  exact I ▸ H.at_owner S.left_form.scope

theorem pre_only (u : K x) (h : x ∈ heads a r) (w : ¬SpecialCut c l x) : c=false := by
  cases c
  · rfl
  have T := S.post rfl
  have J := S.src.lo u
  rcases Nat.eq_or_lt_of_le J with rfl|v
  · exact (w ⟨rfl,rfl⟩).elim
  have := head_disjoint T.2.1 h v
  have := T.2.2.1
  have := S.src.bound u
  omega

theorem witness (u : K x) (g : IsHead a x) (w : ¬SpecialCut c l x)
    (e : y ∈ heads b (owner b (F x))) (v : y < F x) (p : y<m ∨ L y)
    (q : Ray b y (parent b (F x)) z true) :
    ∃ i, Stayed r l a K i ∧ i ∈ heads a (owner a x) ∧ i<x ∧ F i=y := by
  have H := g.ownerCol S.left_form.scope
  obtain ⟨U,J⟩ := S.owner_follows u g
  rw [J] at e
  rcases p with l'|k
  · have fo := (head_mem e).1
    have a' := (S.right.owner S.right_form.scope (S.dst.lo (S.image u)) (S.head u g))
    rw [J] at a'
    have ow := a'.resolve_right (by omega)
    have old := S.inject U S.first (ow.trans S.root.symm)
    have hm := g.at_owner S.left_form.scope
    have lt := g.parent_lt S.left_form.scope
    rw [old] at hm lt ⊢
    rw [ow] at e
    rw [←(S.goal_pair u g w).2,S.early lt] at q
    obtain ⟨i,d,h,Y⟩ := S.screen (S.pre_only u hm w) e l' lt ⟨_,q⟩
    exact ⟨i,.inl ⟨.inr (.inr (.inl ⟨d,h⟩)),h⟩,d,Nat.lt_of_lt_of_le h (S.src.lo u),Y⟩
  obtain ⟨i,d,rfl⟩ := S.onto k
  exact ⟨i,.inr d,S.member U d H e,(S.lt d u).mp v,rfl⟩

theorem partner (u : K x) (g : IsHead a x) (w : ¬SpecialCut c l x)
    (e : y ∈ heads b (owner b (F x))) (v : y < F x) (p : y<m ∨ L y)
    (q : Ray b y (parent b (F x)) z true) :
    ∃ i j, Stayed r l a K i ∧ i ∈ heads a (owner a x) ∧ i<x ∧ F i=y ∧
      Ray a i (parent a x) j true ∧ Stayed r l a K j ∧ F j=z := by
  obtain ⟨i,A,B,T,rfl⟩ := S.witness u g w e v p q
  obtain ⟨h,k⟩ := S.goal_pair u g w
  rw [←k] at q
  obtain ⟨j,R,J,E⟩ := S.pull A h ((g.ownerCol S.left_form.scope).head B) q
  exact ⟨i,j,A,B,T,rfl,R,J,E⟩

#print axioms Stitch.partner

end Stitch
end BLBMS
