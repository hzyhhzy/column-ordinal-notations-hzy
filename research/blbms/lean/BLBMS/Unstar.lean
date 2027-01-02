import BLBMS.Hide
/-! Clearing just one exposed star leaves the stars inside its
height intact. Ordinary normalization takes place at the FS boundary. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem Clip.keep_ray (p : Clip a b) (s : Form a) (r₀ : Ray a x r z true)
    (l : x<b.length) (m : marked b x) : Ray b x r z true := by
  generalize E : true = d at r₀
  cases r₀ with
  | stop h => exact .stop (p.slot l h)
  | hop e u =>
    have w := (Bool.and_eq_true_iff.mp E.symm)
    have k := Nat.lt_trans (e.attached s.scope).1 l
    have t := Nat.lt_of_le_of_lt (s.donor e w.1).2 k
    obtain ⟨_,g,_,h⟩ := p.path s u (Nat.lt_trans (s.dest_lt e) l)
    rw [h t,w.2,p.goal l] at g
    rw [← E]
    exact .hop_star (p.head l e) m g

theorem Sound.selected (s : Sound a) (p : Clip a b)
    (f : ∀ ⦃k⦄, k<b.length → marked b k →
      past a k ≤ b.length ∧ ∀ i, Within a k i → marked a i → marked b i) :
    Sound b := by
  have g := p.coherent s.toCoherent
  refine ⟨g,?_⟩
  intro k K _ m
  have U := p.symm.head K.bound K
  have M := p.weak K.bound m
  obtain ⟨H,T⟩ := s.donor U M
  have L := Nat.lt_of_le_of_lt T (Nat.lt_trans (U.attached s.scope).1 K.bound)
  have A := Nat.lt_trans (past_gt H.bound) L
  rw [←p.goal K.bound]
  obtain ⟨j,v⟩ := f K.bound m
  apply (s.twin U M).move s.toForm (p.closed s.toCoherent H L).skeleton.simple
    (p.whole s.toCoherent U j v).skeleton.simple
  intro x i y j q r w
  change x = i at q; change y = j at r
  subst i; subst j
  rw [Wrap,←p.own A,←p.own K.bound]
  rcases w with e|⟨E,X,F,Y,R⟩
  · exact .inl e
  have l := Nat.lt_of_le_of_lt Y K.bound
  refine .inr ⟨(p.mem (Nat.lt_of_le_of_lt X A)).mp E,X,(p.mem l).mp F,Y,?_⟩
  rcases Nat.eq_or_lt_of_le Y with rfl|J
  · exact p.keep_ray s.toForm R l m
  obtain ⟨d,B,_,W⟩ := p.path s.toForm R l
  exact W (Nat.lt_of_le_of_lt (head_disjoint F (U.at_owner s.scope) J) K.bound) ▸ B

def unstar (a : Graph) (x : Nat) : Graph := a.set x {cell a x with star := false}

@[simp] theorem unstar_length (a : Graph) (x : Nat) : (unstar a x).length=a.length :=
  List.length_set ..

theorem unstar_cell (a : Graph) (x : Nat) (m : i < a.length) :
    cell (unstar a x) i = {cell a i with star := (cell a i).star && !(i==x)} := by
  rw [cell_eq_get (by simpa using m : i < (unstar a x).length)]
  by_cases h : i=x
  · subst i; simp [unstar]
  simp [unstar,beq_eq_false_iff_ne.mpr h,Ne.symm h,cell_eq_get m]

theorem unstar_clip (h : past a x=a.length) : Clip a (unstar a x) := by
  refine ⟨⟨by simp,Nat.le_refl _,?_,?_⟩,?_,?_,?_⟩ <;>
    intro i m <;> have t : i<a.length := by simpa using m
  · rw [unstar_cell _ _ t]
  · rw [unstar_cell _ _ t]
  · rw [dest,dest,unstar_cell _ _ t]
  · unfold marked; rw [unstar_cell _ _ t]; exact fun k => (Bool.and_eq_true_iff.mp k).1
  intro k v
  have u : i ≠ x := by intro j; rw [j,h,unstar_length] at k; omega
  unfold marked; simp [unstar_cell _ _ t,u,show (cell a i).star=true from v]

theorem unstar_same (m : x<a.length) : Same a (unstar a x) x := by
  refine ⟨Nat.le_of_lt m,by simp; omega,?_⟩
  intro i l
  simp only [unstar_cell _ _ (Nat.lt_trans l m),beq_eq_false_iff_ne.mpr (Nat.ne_of_lt l),
    Bool.not_false,Bool.and_true]

theorem Healthy.unstar (s : Healthy a) (h : past a x=a.length) (v : ClearAt a x) :
    Healthy (BLBMS.unstar a x) := by
  have c := unstar_clip h
  refine ⟨s.1.selected c ?_,c.finished s.2⟩
  intro k m l
  refine ⟨by rw [unstar_length]; exact past_le _ _,?_⟩
  intro i u d
  have r : i≠x := fun g => v _ (g ▸ u) (c.weak m l)
  unfold marked; simp [unstar_cell _ _ u.bound,r,show (cell a i).star=true from d]

#print axioms Healthy.unstar
end BLBMS
