import BLBMS.Frozen
/-! A pasted suffix, possibly cut short, before completion. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}


structure Panel (a u : Graph) (r l t d δ : Nat) (F : Nat → Nat) : Prop
    extends Transport a u r l t d δ F where
  first : Coherent a
  next : Coherent u
  clearL : ClearAt a r
  clearR : ClearAt u t
  edges : ∀ ⦃x⦄, l≤x → IsHead a x → dest u (x+d)=F (dest a x) ∧
    parent u (x+d)=F (parent a x) ∧ (cell u (x+d)).star=(cell a x).star

theorem Paste.panel (p : Paste a u r l t d δ F) (s : ClearAt a r) (k : ClearAt u t)
    (v : ∀ ⦃x⦄, l≤x → IsHead a x → Carried a u r t d x F) :
    Panel a u r l t d δ F :=
  ⟨p.toTransport,p.coherent,p.result,s,k,fun _ h g => ⟨(v h g).fixed,
    p.parent h g (v h g).addr,(v h g).star⟩⟩


namespace Panel
variable (M : Panel a u r l t d δ F)
include M


theorem crop (s : Same a a' a'.length) (p : Same u b' b'.length)
    (v : l≤a'.length) (j : b'.length=a'.length+d) :
    Panel a' b' r l t d δ F := by
  have w : l+d≤b'.length := by omega
  have S := s.clip.coherent M.first
  have T := p.clip.coherent M.next
  have R := M.toRelocate.bridge.restrict M.next.toForm s p v w (by omega)
  have H := R.left.col.bound
  have K := R.right.col.bound
  refine ⟨⟨⟨⟨R.left,R.right,j,?_,?_⟩,R.saved,R.rise,R.early,R.root,M.lateEq,R.prior,
    R.line⟩,?_,S.toForm⟩,S,T,s.clear H M.clearL,p.clear K M.clearR,?_⟩
  · rw [←p.key.depth K,←s.key.depth H,M.base]
  · intro x e h
    rw [←p.key.depth (by omega : x+d<b'.length),←s.key.depth h,M.depth e (Nat.lt_of_lt_of_le h s.left)]
  · rw [←p.key.vis K]; exact M.view
  intro x h g
  have A : x+d<b'.length := by have := g.bound; omega
  rw [←p.dest A,←p.key.root A,←p.eq A,←s.dest g.bound,←s.key.root g.bound,←s.eq g.bound]
  exact M.edges h (s.symm.key.head g.bound g)

theorem ends (h : l=past a r) : l+d=past u t := by
  apply Nat.le_antisymm M.target.inside
  rcases Nat.eq_or_lt_of_le M.source.stop with w|w
  · have := M.len
    have := past_le u t
    omega
  apply past_min M.target.beginLt (M.bound w)
  rw [M.base,M.depth (Nat.le_refl _) w]
  exact Nat.add_le_add_right (by rw [h] at w ⊢; exact past_depth w) _

theorem mark (h : l≤x) (v : x<a.length) : marked u (x+d) ↔ marked a x := by
  rcases vertex v with g|g
  · exact iff_of_false ((M.col h g).clear M.next.toForm) (g.clear M.first.toForm)
  rw [marked,marked,(M.edges h g).2.2]

theorem clear (h : l≤x) (v : x<a.length) : ClearAt u (x+d) ↔ ClearAt a x := by
  constructor
  · intro U z k m
    rcases Nat.lt_or_ge z l with c|c
    · have S := M.source.safe M.sourceForm (fun _ g => M.clearL _ g)
      exact Nat.not_lt_of_ge (Nat.le_trans (S c m) h) k.2
    have Z := Nat.lt_trans k.1 v
    refine U (z+d) ⟨Nat.add_lt_add_right k.1 _,?_⟩ ((M.mark c Z).mpr m)
    rw [M.past c Z]
    exact Nat.add_lt_add_right k.2 _
  intro V y g w
  rcases Nat.lt_or_ge y (l+d) with e|e
  · have S := M.target.safe M.next.toForm (fun _ k => M.clearR _ k)
    exact Nat.not_lt_of_ge (Nat.le_trans (S e w) (Nat.add_le_add_right h _)) g.2
  obtain ⟨z,f,k,rfl⟩ := M.late e (Nat.lt_trans g.1 g.bound)
  have C := g.2
  rw [M.past f k] at C
  exact V z ⟨Nat.lt_of_add_lt_add_right g.1,Nat.lt_of_add_lt_add_right C⟩ ((M.mark f k).mp w)

end Panel
end BLBMS
