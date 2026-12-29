import BLBMS.Completion

namespace BLBMS
set_option autoImplicit false

@[simp] theorem length_forget (a : Graph) : (forget a).length = a.length := by
  simp [forget]

@[simp] theorem length_canon (a : Graph) : (canon a).length = a.length := by
  simp [canon]

@[simp] theorem key_forget (a : Graph) : key (forget a) = key a := by
  simp [forget,key, Function.comp_def]

@[simp] theorem key_canon (a : Graph) : key (canon a) = key a := by simp [canon]

@[simp] theorem length_start (n : Nat) : (start n).length = 2*n+1 := by simp [start]

@[simp] theorem length_key (a : Graph) : (key a).length = a.length := by simp [key]

theorem Less.irrefl (a : Graph) : ¬Less a a := List.lex_irrefl precedes_irrefl _

theorem Less.trans {a b c : Graph} (h : Less a b) (g : Less b c) : Less a c :=
  List.lex_trans precedes_trans h g

theorem Less.asymm {a b : Graph} (h : Less a b) : ¬Less b a :=
  fun g => Less.irrefl _ (h.trans g)

theorem key_trichotomy (a b : Graph) : Less a b ∨ key a = key b ∨ Less b a := by
  unfold Less
  generalize key a = u
  generalize key b = v
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl .nil
  | cons x xs ih =>
    cases v with
    | nil => exact .inr (.inr .nil)
    | cons y ys =>
      rcases precedes_tri x y with h|rfl|h
      · exact .inl (.rel h)
      · rcases ih ys with t|rfl|t
        · exact .inl (.cons t)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.cons t))
      · exact .inr (.inr (.rel h))

theorem key_prefix {a b : Graph} (p : a <+: b) : key a <+: key b :=
  p.map _

theorem proper_prefix {a b : Graph} (p : key a <+: key b) (l : a.length < b.length) :
    Less a b := by
  have m : (key a).length < (key b).length := by simpa using l
  unfold Less
  generalize key a = u at p m ⊢
  generalize key b = v at p m ⊢
  obtain ⟨w,rfl⟩ := p
  cases w with
  | nil => simp at m
  | cons z zs =>
    clear m
    induction u with
    | nil => exact .nil
    | cons x xs ih => exact .cons ih

theorem comesBack_iff {a : Graph} {i : Nat} (h : i < a.length) :
    comesBack a i ↔ ∃ j, ∃ hj : j < a.length, i < j ∧ a[j].depth ≤ a[i].depth := by
  simp only [comesBack,List.any_eq_true,cell,List.getElem?_eq_getElem h,Option.getD_some,
             decide_eq_true_eq,List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨x,⟨j,hj,rfl⟩,d⟩
    exact ⟨i+1+j,by omega,by omega,d⟩
  · rintro ⟨j,hj,l,d⟩
    refine ⟨a[j],⟨j-(i+1),by omega,?_⟩,d⟩
    congr 1
    omega

theorem comesBack_canon_take (a : Graph) (k i : Nat) (h : i < (a.take k).length) :
    comesBack ((canon a).take k) i = comesBack (a.take k) i := by
  have e : i < ((canon a).take k).length := by simpa using h
  apply Bool.eq_iff_iff.mpr
  rw [comesBack_iff e,comesBack_iff h]
  simp [canon,forget,norm]

theorem comesBack_up (a : Graph) (k i : Nat) (h : i < (a.take k).length) :
    comesBack (a.take k) i → comesBack a i := by
  have hi : i < a.length := by simp at h; omega
  rw [comesBack_iff h, comesBack_iff hi]
  rintro ⟨j,hj,l,d⟩
  exact ⟨j,by simp at hj; omega,l,by simpa using d⟩

/-- Close all open containers at the cut, erase precisely the exposed
right-spine stars and throw away the previous scan's transient names. -/
def cut (k : Nat) (a : Graph) := canon (a.take k)

@[simp] theorem length_cut (a : Graph) (k : Nat) : (cut k a).length = min k a.length := by
  simp [cut]

@[simp] theorem key_cut (a : Graph) (k : Nat) : key (cut k a) = (key a).take k := by
  rw [cut,key_canon]
  simp [key]

@[simp] theorem cut_canon (a : Graph) (k : Nat) : cut k (canon a) = cut k a := by
  refine List.ext_getElem (by simp) ?_
  intro i h₁ h₂
  have h : i < (a.take k).length := by simpa using h₂
  have d := comesBack_up a k i h
  have e := comesBack_canon_take a k i h
  simp only [cut,canon,forget,norm,List.getElem_map,List.getElem_mapIdx,List.getElem_take] at *
  rw [e]
  by_cases u : comesBack (a.take k) i
  · simp [u,d u]
  · simp [u]

@[simp] theorem canon_idem (a : Graph) : canon (canon a) = canon a := by
  have h := cut_canon a a.length
  simpa [cut, List.take_of_length_le (show (canon a).length ≤ a.length by simp)] using h

@[simp] theorem cut_cut (a : Graph) (i j : Nat) :
    cut i (cut j a) = cut (min i j) a := by
  change cut i (canon (a.take j)) = _
  rw [cut_canon, cut, List.take_take]
  rfl

def Prefix (a b : Graph) := ∃ k, cut k b = a

theorem Prefix.trans {a b c : Graph} (h : Prefix a b) (p : Prefix b c) :
    Prefix a c := by
  obtain ⟨j,rfl⟩ := p
  obtain ⟨i,rfl⟩ := h
  exact ⟨min i j,(cut_cut _ _ _).symm⟩

theorem Prefix.of_list {a b : Graph} (p : a <+: b) : Prefix (canon a) (canon b) := by
  obtain ⟨d,rfl⟩ := p
  exact ⟨a.length,by rw [cut_canon]; simp [cut]⟩

theorem Prefix.len {a b : Graph} (h : Prefix a b) : a.length ≤ b.length := by
  obtain ⟨i,rfl⟩ := h
  rw [length_cut]; exact Nat.min_le_right _ _

theorem Prefix.canonical {a b : Graph} (h : Prefix a b) : canon a = a := by
  obtain ⟨i,rfl⟩ := h
  simp [cut]

theorem Prefix.full {a b : Graph} (h : Prefix a b) : cut a.length b = a := by
  obtain ⟨i,rfl⟩ := h
  rw [length_cut]
  by_cases l : i ≤ b.length
  · rw [Nat.min_eq_left l]
  simp [cut, Nat.min_eq_right (Nat.le_of_not_ge l), List.take_of_length_le (Nat.le_of_not_ge l)]

theorem Prefix.linear {a b c : Graph} (h : Prefix a c) (k : Prefix b c)
    (l : a.length ≤ b.length) : Prefix a b := by
  refine ⟨a.length, ?_⟩
  calc
    cut a.length b = cut a.length (cut b.length c) := by rw [k.full]
    _ = a := by rw [cut_cut,Nat.min_eq_left l,h.full]

theorem Prefix.less {a b : Graph} (h : Prefix a b) (l : a.length < b.length) :
    Less a b := by
  apply proper_prefix _ l
  obtain ⟨i,rfl⟩ := h
  rw [key_cut]
  exact List.take_prefix _ _

theorem seed_clear (n : Nat) : ∀ z ∈ seed n, z.star = false := by
  induction n with
  | zero => simp [col]
  | succ n ih =>
    rw [seed_succ]
    intro z h
    rcases List.mem_append.mp h with h|h
    · exact ih z h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rfl

theorem forget_eq_canon {a : Graph} (h : ∀ z ∈ a, z.star = false) :
    forget a = canon a := by
  refine List.ext_getElem (by simp) ?_
  intro i l _
  have v : i < a.length := by simpa using l
  have t := h a[i] (List.getElem_mem v)
  simp [canon,forget,norm,t]

theorem start_eq_canon (n : Nat) : start n = canon (seed n) :=
  forget_eq_canon (seed_clear n)

@[simp] theorem canon_start (n : Nat) : canon (start n) = start n := by
  rw [start_eq_canon,canon_idem]

theorem start_prefix {n m : Nat} (l : n ≤ m) : Prefix (start n) (start m) := by
  rw [start_eq_canon,start_eq_canon]
  exact Prefix.of_list (seed_prefix l)

theorem start_lt {n m : Nat} (l : n < m) : Less (start n) (start m) :=
  (start_prefix (Nat.le_of_lt l)).less (by simp; omega)

theorem Next.canonical {a b : Graph} {n : Nat} (h : Next a n b) : canon b = b := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact canon_idem _

theorem Standard.canonical {a : Graph} (p : Standard a) : canon a = a := by
  obtain ⟨n,h⟩ := p
  cases h with
  | here => exact canon_start _
  | next _ h =>
    obtain ⟨_,e⟩ := h
    exact e.canonical

theorem Prefix.refl {a : Graph} (p : canon a = a) : Prefix a a :=
  ⟨a.length,by simp [cut,p]⟩

theorem Prefix.eq {a b : Graph} (h : Prefix a b) (l : a.length = b.length)
    (b0 : canon b = b) : a = b := by
  have k := h.full
  rw [l] at k
  simpa [cut,b0] using k.symm

theorem Prefix.cases {a b : Graph} (h : Prefix a b) (p : canon b = b) :
    a = b ∨ Less a b := by
  rcases Nat.eq_or_lt_of_le h.len with e|l
  · exact .inl (h.eq e p)
  · exact .inr (h.less l)

end BLBMS
