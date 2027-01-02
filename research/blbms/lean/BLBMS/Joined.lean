import BLBMS.Bridge
/-! Ownership, including the common column across the two openings. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


namespace Stitch
variable (S : Stitch a b r l t m K L F c)
include S


theorem inside (u : K x) : F x < past b t ↔ x < past a r := by
  constructor
  · intro p
    apply Nat.lt_of_not_ge; intro v
    obtain ⟨y,h,_,e,d⟩ := S.src.floor S.left.inside v u
    have A := S.shift h
    have B := past_depth (Nat.lt_of_le_of_lt v (S.src.bound u))
    have D := past_gap (Nat.lt_of_lt_of_le S.right.beginLt (S.dst.lo (S.image h)))
      (Nat.lt_of_le_of_lt ((S.le h u).mpr e) p)
    omega
  intro p
  apply Nat.lt_of_not_ge; intro v
  obtain ⟨y,h,_,e,d⟩ := S.dst.floor S.right.inside v (S.image u)
  obtain ⟨z,q,rfl⟩ := S.onto h
  have A := S.shift q
  have B := past_depth (Nat.lt_of_le_of_lt v (S.dst.bound (S.image u)))
  have D := past_gap (Nat.lt_of_lt_of_le S.left.beginLt (S.src.lo q))
    (Nat.lt_of_le_of_lt ((S.le q u).mp e) p)
  omega

theorem shared (u : K x) : F x ∈ heads b t ↔ x ∈ heads a r := by
  rw [head_spec,head_spec]
  have := S.shift u
  have := S.inside u
  have := S.src.lo u
  have := S.dst.lo (S.image u)
  have := S.left.beginLt
  have := S.right.beginLt
  unfold Within
  omega

theorem first : Stayed r l a K r := .inl ⟨.inr (.inl rfl),S.left.beginLt⟩

theorem fixed (h : x<r) : Stayed r l a K x :=
  .inl ⟨.inl h,Nat.lt_trans h S.left.beginLt⟩

theorem owner_follows (u : K x) (h : IsHead a x) :
    Stayed r l a K (owner a x) ∧ owner b (F x)=F (owner a x) := by
  have H := h.at_owner S.left_form.scope
  rcases S.left.owner S.left_form.scope (S.src.lo u) h with k|k
  · rw [k] at H ⊢
    exact ⟨S.first,(owner_equal ((S.shared u).mpr H)).trans S.root.symm⟩
  have v := S.src.upward k (head_within H) u
  exact ⟨.inr v,owner_equal ((S.mem v u).mpr H)⟩

theorem keeps_head (u : Stayed r l a K x) (h : IsHead a x) :
    IsHead b (F x) ∧ Stayed r l a K (owner a x) ∧ owner b (F x)=F (owner a x) := by
  rcases S.head_pos u h with v|⟨g,e⟩|v
  · have z := Nat.lt_trans (h.attached S.left_form.scope).1 v
    rw [S.early v,S.early z]
    have q := Nat.lt_trans v S.left.beginLt
    exact ⟨S.saved.key.head q h,S.fixed z,(S.saved.key.own q).symm⟩
  · rw [owner_equal g,S.root]
    exact ⟨S.right.col.head (S.prior g e).1,S.first,owner_equal (S.prior g e).1⟩
  exact ⟨S.head v h,S.owner_follows v h⟩

theorem keeps_col (u : Stayed r l a K x) (h : IsCol a x) : IsCol b (F x) := by
  rcases S.col_pos u h with v|rfl|v
  · rw [S.early v]
    exact S.saved.key.col (Nat.lt_trans v S.left.beginLt) h
  · rw [S.root]; exact S.right.col
  exact S.col v h

theorem keeps_slot (u : Stayed r l a K x) (h : Slot a i x) :
    Stayed r l a K i ∧ Slot b (F i) (F x) := by
  rcases h.position with rfl|e
  · exact ⟨u,(S.keeps_col u h.col).slot⟩
  obtain ⟨A,H,q⟩ := S.keeps_head u (h.col.head e)
  rw [owner_equal e] at H q
  exact ⟨H,q ▸ A.slot S.right_form.scope⟩

theorem goal_pair (u : K x) (h : IsHead a x) (v : ¬SpecialCut c l x) :
    Stayed r l a K (parent a x) ∧ F (parent a x)=parent b (F x) := by
  obtain ⟨g,k⟩ := S.goal u h v
  obtain ⟨p,m⟩ := S.keeps_slot g (S.left_form.link h).target
  rw [k] at m
  exact ⟨p,m.unique (S.right_form.link (S.head u h)).target⟩

theorem inject (u : Stayed r l a K x) (v : Stayed r l a K y) (h : F x=F y) : x=y := by
  rcases Nat.lt_trichotomy x y with q|q|q
  · have := S.strict_order u v q; omega
  · exact q
  have := S.strict_order v u q; omega

end Stitch
end BLBMS
