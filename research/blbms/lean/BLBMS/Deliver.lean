import BLBMS.Cargo
/-! The root of a post-cut is read from the supply. Its proper
descendants use the boundary map of the reduced skeleton. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}


theorem Parallel.update {R : Rel} (p : Parallel a l b m G R)
    (q : ∀ ⦃x⦄, Core a l x → F x=G x) (g : ∀ x y, R x y → F x=y) :
    Parallel a l b m F (IsMap F) := by
  refine ⟨p.left,p.right,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x h; rw [q h]; exact p.image h
  · intro y h
    obtain ⟨x,w,c⟩ := p.onto h
    exact ⟨_,w,(q w).trans c⟩
  · intro x y i j w; rw [q i,q j]; exact p.strict i j w
  · intro x i; rw [q i]; exact p.depth i
  · intro x i; rw [q i]; exact p.kind i
  · intro x i; rw [q i]; exact p.mark i
  · intro x i k; rw [q i]; exact p.bound i k
  · intro x i k t; rw [q i,q (i.next k t)]; exact p.edge i k t
  intro x i k t; rw [q i]; exact g _ _ (p.outer i k t)

namespace CargoMap
variable (H : CargoMap a b r l t m F)
include H

theorem handles (u : Core a l x) (g : IsHead a x) :
    Stayed r l a (Cargo a l) (dest a x) ∧ F (dest a x)=dest b (F x) := by
  rcases Nat.lt_trichotomy (dest a x) l with e|e|e
  · refine ⟨.inl ⟨?_,e⟩,H.inside.outer u g (Nat.le_of_lt e)⟩
    exact Port.goal H.left H.origin.good.1.toForm g (.late (Nat.le_of_lt (H.low u)))
  · exact ⟨.inr (.inl e),H.inside.outer u g (Nat.le_of_eq e)⟩
  exact ⟨.inr (.inr (u.next g e)),H.inside.edge u g e⟩

theorem stitch : Stitch a b r l t m (Cargo a l) (Cargo b m) F true := by
  refine ⟨H.toBridge,H.map,fun _ => H.off,?_,by simp,?_,fun _ => .inl rfl,?_⟩
  · intro x k g w
    exact H.handles (k.resolve_left (fun v => w ⟨rfl,v⟩)) g
  · exact fun _ => ⟨H.origin.head,H.origin.top,H.origin.final,H.origin.bare,.inl rfl,
      H.point,H.result.final⟩
  exact fun e => (Nat.ne_of_lt (head_mem H.origin.top).2.1 e).elim

theorem deliver (d : l ≤ m) (v : Healthy (b.take (m+1))) :
    Weld ⟨a,r,false⟩ ⟨b.take (m+1),t,false⟩ ⟨b,t,false⟩ l r l t m
      (Cargo a l) (Cargo b m) F true := by
  have k := H.result.head.bound
  have g : (b.take (m+1)).length=m+1 := List.length_take.trans (Nat.min_eq_left k)
  have U := Same.cut b (m+1)
  have j := head_within H.result.top
  have f := j.1
  have n : t<(b.take (m+1)).length := by omega
  have V : Frame.Ok ⟨b.take (m+1),t,false⟩ := ⟨v,U.key.col n H.result.col,
    past_take _ _ _ j.2,U.clear n (H.result.path.earlier j)⟩
  exact ⟨⟨H.stitch,H.origin.ok,H.result.ok,d,H.view,.inl rfl,H.root.symm,rfl,
    fun e => (Nat.ne_of_lt (head_mem H.origin.top).2.1 e).elim,fun _ _ => rfl⟩,
    .inr ⟨rfl,H.origin.top⟩,V,U.symm,rfl,rfl,g⟩

end CargoMap
end BLBMS
