import BLBMS.Scanner

/-! Cut a right suffix and optionally clear any stars on the surviving
right branch. Neither operation changes a consumed partner. -/
namespace BLBMS
set_option autoImplicit false

structure Clip (a b : Graph) : Prop extends Window a b b.length where
  goal : ∀ ⦃i⦄, i < b.length → dest a i = dest b i
  weak : ∀ ⦃i⦄, i < b.length → marked b i → marked a i
  back : ∀ ⦃i⦄, i < b.length → past a i < b.length → marked a i → marked b i

variable {a b c : Graph} {i j t r x y z k : Nat} {d : Bool}

theorem Clip.refl (a : Graph) : Clip a a :=
  ⟨.of_eq (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => rfl),
    fun _ _ => rfl,fun _ _ => id,fun _ _ _ => id⟩

theorem Clip.take (a : Graph) (n : Nat) : Clip a (a.take n) := by
  have h : ∀ i, i < (a.take n).length → cell a i = cell (a.take n) i := by
    intro i e
    rw [List.length_take] at e
    exact (take_cell a (by omega)).symm
  refine ⟨take_window _ _,?_,?_,?_⟩
  · intro i l; exact congrArg Cell.goal (h i l)
  · intro i l; unfold marked; rw [h i l]; exact id
  intro i l _; unfold marked; rw [h i l]; exact id

theorem Clip.trans (p : Clip a b) (q : Clip b c) : Clip a c := by
  refine ⟨⟨Nat.le_trans q.left p.left,q.right,?_,?_⟩,?_,?_,?_⟩ <;>
    intro i l <;> have f := Nat.lt_of_lt_of_le l q.left
  · exact (p.depth f).trans (q.depth l)
  · exact (p.addr f).trans (q.addr l)
  · exact (p.goal f).trans (q.goal l)
  · exact fun u => p.weak f (q.weak l u)
  intro v w
  have u := Nat.lt_of_lt_of_le v q.left
  exact q.back l (by rw [← p.past_eq u]; exact v) (p.back f u w)

theorem cell_ext {x y : Cell}
    (d : x.depth = y.depth) (e : x.addr = y.addr) (m : x.star = y.star)
    (g : x.goal = y.goal) : x = y := by
  cases x; cases y; simp_all

theorem Clip.plain (p : Clip a b) (s : Form a) (e : IsCol b i) :
    cell b i = col (cell b i).depth := by
  have q := s.plain (p.symm.col e.bound e)
  refine cell_ext rfl ?_ ?_ ?_
  · rw [← p.addr e.bound,q]; rfl
  · apply Bool.eq_false_iff.mpr
    intro h
    have k := p.weak e.bound h
    unfold marked at k
    rw [q] at k
    contradiction
  change dest b i = _
  rw [← p.goal e.bound,dest,q]; rfl

theorem Clip.form (p : Clip a b) (s : Form a) : Form b := by
  refine ⟨p.scoped s.scope,fun _ => p.plain s,?_⟩
  intro x h
  have l := h.bound
  have e := p.symm.head l h
  have k := s.link e
  have o := Nat.lt_trans (e.attached s.scope).1 l
  have v := Nat.lt_trans k.pastTarget o
  constructor
  · rw [← p.root l,← p.goal l]
    exact p.slot v k.target
  · rw [← p.own l,← p.goal l]
    exact k.pastTarget
  · rw [← p.root l,← p.goal l,← p.own l]
    intro m
    rw [← p.past_eq (Nat.lt_of_le_of_lt (k.closed m) o)]
    exact k.closed m
  intro u
  rw [← p.own l,← p.root l,← p.goal l]
  have m := k.donor (p.weak l u)
  rw [← p.past_eq (Nat.lt_of_le_of_lt m.2 o)]
  exact m

theorem Clip.path (p : Clip a b) (s : Form a) (h : Ray a x r z d) (l : x < b.length) :
    ∃ f, Ray b x r z f ∧ (f = true → d = true) ∧ (past a x < b.length → f = d) := by
  induction h with
  | stop k => exact ⟨true,.stop (p.slot l k),id,fun _ => rfl⟩
  | @hop x r z d e u ih =>
    have m := Nat.lt_trans (s.dest_lt e) l
    obtain ⟨f,v,w,q⟩ := ih m
    have k := p.head l e
    have V : Ray b (dest b x) r z f := p.goal l ▸ v
    refine ⟨_,.hop k V,?_,?_⟩
    · intro i
      obtain ⟨a',b'⟩ := Bool.and_eq_true_iff.mp i
      exact Bool.and_eq_true_iff.mpr ⟨p.weak l a',w b'⟩
    intro i
    by_cases F : marked a x
    · have Y := (s.donor e F).2
      have cmp := q (Nat.lt_of_le_of_lt Y (Nat.lt_trans (e.attached s.scope).1 l))
      rw [show (cell b x).star = true from p.back l i F,
        show (cell a x).star = true from F, cmp]
    have E := show ¬marked b x from fun h => F (p.weak l h)
    unfold marked at *
    simp [E,F]

theorem Clip.liftStar (p : Clip a b) (h : Ray b x r z true) :
    Ray a x r z true := by
  generalize g : true = d at h
  induction h with
  | stop k => exact .stop (p.symm.slot k.bound k)
  | hop e _ ih =>
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp g.symm
    apply Ray.hop_star (p.symm.head e.bound e) (p.weak e.bound u)
    rw [p.goal e.bound]
    simpa only [u,Bool.true_and] using ih v.symm

theorem Clip.coherent (p : Clip a b) (s : Coherent a) : Coherent b := by
  refine ⟨p.form s.toForm,?_⟩
  intro t x y d h
  obtain ⟨m,n,l,v⟩ := h
  have w := (head_within n).bound
  have l' := Nat.lt_trans l w
  have i := (p.mem l').mpr m
  have j := (p.mem w).mpr n
  have q : NextHead a t x y := by
    refine ⟨i,j,l,?_⟩
    intro k e u
    rcases Nat.lt_or_ge k y with z|z
    · exact v _ ((p.mem (Nat.lt_trans z w)).mp e) u
    exact z
  obtain ⟨z,d',u,m⟩ := s.next (p.symm.col d.bound d) q
  obtain ⟨f,u',_,j'⟩ := p.path s.toForm u l'
  have R := j' (Nat.lt_of_le_of_lt (head_disjoint i j l) w)
  unfold Seam
  rw [← p.root w,← p.goal w]
  subst f
  exact ⟨_,_,u',m⟩

theorem Clip.partners (p : Clip a b) (s : Form a) (u : IsCol a t)
    (m : i ∈ heads a t) (l : i < b.length) :
    BLBMS.partners a r t i = BLBMS.partners b r t i := by
  have v := Nat.lt_trans (head_mem m).1 l
  apply Asc.congr (asc_partners _ _ _ _) (asc_partners _ _ _ _)
  intro x
  rw [partner_spec s u,partner_spec (p.form s) (p.col v u)]
  constructor
  · rintro ⟨e,k,z,q⟩
    obtain ⟨j,w,_,g⟩ := p.path s q (Nat.lt_trans k l)
    have U := g (Nat.lt_of_le_of_lt (head_disjoint e m k) l)
    subst j
    exact ⟨(p.mem (Nat.lt_trans k l)).mp e,k,_,w⟩
  rintro ⟨e,k,z,q⟩
  exact ⟨(p.mem (Nat.lt_trans k l)).mpr e,k,_,p.liftStar q⟩

theorem Clip.rank_dest (p : Clip a b) (s : Form a) (e : IsHead b i) :
    rank a (parent a i) (dest a i) = rank b (parent b i) (dest b i) := by
  have l := e.bound
  have E := p.symm.head l e
  have u := s.link E
  rw [← p.root l,← p.goal l]
  have q := Nat.lt_trans (E.attached s.scope).1 l
  rcases u.target.position with h|h
  · rw [h,rank_end,rank_end,p.whole (Nat.lt_of_le_of_lt (u.closed h) q)]
  exact p.rank_head (Nat.lt_trans u.pastTarget q) h

theorem Clip.finished (p : Clip a b) (s : Finished a) : Finished b := by
  have u := p.coherent s.toCoherent
  refine ⟨u,(processed_iff u).mpr ?_⟩
  suffices ∀ k, k ≤ b.length → Processed b k from this b.length (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _ t x _ _ g; omega
  | succ k ih =>
    intro K t x q h m
    have G := ih (by omega)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with rfl|m'
    · have f := q.head h
      have Q := p.symm.col q.bound q
      have M := (p.mem f.bound).mpr h
      apply G.here u q h
      rw [← p.rank_dest s.toForm f,← p.root f.bound,countAt,
        ← p.partners s.toForm Q M f.bound]
      exact Counted.direct s.toForm (s.processed Q M (Q.head M).bound) (Q.head M)
    exact G q h m'

end BLBMS
