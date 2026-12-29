import BLBMS.Twin
/-! Cuts between whole star intervals and cuts followed by clearing
all stars on the right branch. -/
namespace BLBMS
set_option autoImplicit false
variable {a b : Graph} {h k x y z n i : Nat}

def Safe (a : Graph) (n : Nat) := ∀ ⦃x⦄, x < n → marked a x → past a x ≤ n

theorem Same.twin (u : Same a b n) (s : Coherent a) (g : Coherent b)
    (H : IsHead a h) (K : IsHead a k) (V : past a h < n)
    (m : past a k ≤ n) (v : past b k ≤ n) (t : Twin a h k) : Twin b h k := by
  apply t.move s.toForm (u.closed s g H V).skeleton.simple (u.whole s g K m v).skeleton.simple
  intro x i y j q r w
  change x = i at q
  change y = j at r
  subst i; subst j
  have F := Nat.lt_trans (past_gt H.bound) V
  have G := Nat.lt_of_lt_of_le (past_gt K.bound) m
  rw [Wrap,←u.key.own F,←u.key.own G]
  rcases w with p|⟨A,U,B,W,R⟩
  · exact .inl p
  have L := Nat.lt_of_le_of_lt W G
  exact .inr ⟨(u.key.mem (Nat.lt_of_le_of_lt U F)).mp A,U,(u.key.mem L).mp B,W,
    u.ray s.toForm R L⟩

theorem Same.mirror (p : Same a b n) (s : Sound a) (g : Coherent b)
    (v : IsHead a x) (m : marked a x) (l : past a x ≤ n) (u : past b x ≤ n) :
    Twin b (BLBMS.dest b x) x := by
  have J := Nat.lt_of_lt_of_le (past_gt v.bound) l
  obtain ⟨H,k⟩ := s.donor v m
  rw [←p.dest J]
  exact p.twin s.toCoherent g H v
    (Nat.lt_of_le_of_lt k (Nat.lt_trans (v.attached s.scope).1 J)) l u (s.twin v m)

theorem Same.mirrors (p : Same a b n) (s : Sound a) (g : Coherent b)
    (e : Safe a n) : Mirrors b n := by
  intro x v u m
  have j := Nat.lt_of_lt_of_le (past_gt v.bound) u
  have l := (p.mark j).mpr m
  exact p.mirror s g (p.symm.key.head j v) l (e j l) u

theorem Safe.end_of (a : Graph) : Safe a a.length := fun _ _ _ => past_le _ _

theorem Safe.plug (s : Safe a n) (p : Same a b n) (g : Sound a) (L : b.length = n) :
    Sound b := by
  have U := p
  rw [←L] at U
  have V := U.clip.coherent g.toCoherent
  exact ⟨V,L.symm ▸ p.mirrors g V s⟩

theorem Sound.take (g : Sound a) (s : Safe a n) (m : n ≤ a.length) : Sound (a.take n) :=
  s.plug (prefix_same m).symm g (by simp [Nat.min_eq_left m])

theorem Sound.cover (s : Sound a) (p : Clip a b) (v : Exposed b) : Sound b := by
  have g := p.coherent s.toCoherent
  refine ⟨g,?_⟩
  intro k K _ m
  have Z := v K.bound m
  have G := p.symm.past_eq Z
  have U := p.symm.head K.bound K
  have M := p.weak K.bound m
  obtain ⟨H,T⟩ := s.donor U M
  have L := Nat.lt_of_le_of_lt T (Nat.lt_trans (U.attached s.scope).1 K.bound)
  have A := Nat.lt_trans (past_gt H.bound) L
  rw [←p.goal K.bound]
  apply (s.twin U M).move s.toForm (p.closed s.toCoherent H L).skeleton.simple
    (p.closed s.toCoherent U (G ▸ Z)).skeleton.simple
  intro x i y j q r w
  change x = i at q; change y = j at r
  subst i; subst j
  rw [Wrap,←p.own A,←p.own K.bound]
  rcases w with e|⟨E,X,F,Y,R⟩
  · exact .inl e
  have l := Nat.lt_of_le_of_lt Y K.bound
  refine .inr ⟨(p.mem (Nat.lt_of_le_of_lt X A)).mp E,X,(p.mem l).mp F,Y,?_⟩
  obtain ⟨d,B,_,W⟩ := p.path s.toForm R l
  have u : past a y < b.length := by
    rcases Nat.eq_or_lt_of_le Y with rfl|J
    · exact G ▸ Z
    exact Nat.lt_of_le_of_lt (head_disjoint F (U.at_owner s.scope) J) K.bound
  exact W u ▸ B

theorem Sound.norm (s : Sound a) : Sound (BLBMS.norm a) :=
  s.cover (norm_clip a) (norm_exposed a)

theorem Sound.cut (s : Sound a) (n : Nat) : Sound (BLBMS.norm (a.take n)) :=
  s.cover ((Clip.take _ _).trans (norm_clip _)) (norm_exposed _)

end BLBMS
