import BLBMS.StarTrial
/-! Every omitted live head has a nearest retained head with the same parent. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {K L : Nat → Prop}

theorem first_in (P : Nat → Prop) {i : Nat} (h : P i) :
    ∃ j, P j ∧ ∀ k, P k → j ≤ k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases w : ∃ j, j < i ∧ P j
    · obtain ⟨j,l,r⟩ := w
      exact ih j l r
    exact ⟨i,h,fun k p => Nat.le_of_not_gt fun l => w ⟨k,l,p⟩⟩

theorem Coherent.parent_between (s : Coherent a) (o : IsCol a r)
    (h : x ∈ heads a r) (j : y ∈ heads a r) (u : z ∈ heads a r)
    (l : x<y) (m : y≤z) (k : parent a z=parent a x) :
    parent a y=parent a x := by
  rcases Nat.eq_or_lt_of_le m with rfl|e
  · exact k
  have v := s.addr o h j l
  have w := s.addr o j u e
  have b : (cell a x).addr = (cell a z).addr := by
    rw [←(root_address s.scope (o.head h).bound (o.head h).kind).2,
        ←(root_address s.scope (o.head u).bound (o.head u).kind).2,k]
  have d : (cell a y).addr = (cell a x).addr := by omega
  rw [parent,parent,owner_equal j,owner_equal h,d]

theorem Band.guide (s : Band a l K) (p : ∀ i, K i → L i)
    (h : l≤x) (k : x<a.length) (u : ClearAt a x) (n : ¬L x) :
    IsHead a x ∧ marked a x ∧ ¬BoundLeft a x ∧
      ∃ y, L y ∧ y ∈ heads a (owner a x) ∧ x<y ∧ parent a y=parent a x ∧
      ∀ z, L z → z ∈ heads a (owner a x) → x<z → y≤z := by
  obtain ⟨e,m,f,z,w,j,t,v⟩ := s.missing h k u (fun q => n (p _ q))
  obtain ⟨y,⟨l,h,c⟩,b⟩ := first_in
    (fun i => L i ∧ i ∈ heads a (owner a x) ∧ x<i) (i:=z) ⟨p _ w,j,t⟩
  exact ⟨e,m,f,y,l,h,c,s.form.parent_between (e.ownerCol s.form.scope)
    (e.at_owner s.form.scope) h j c (b _ ⟨p _ w,j,t⟩) v,
    fun _ l h g => b _ ⟨l,h,g⟩⟩

#print axioms Band.guide
end BLBMS
