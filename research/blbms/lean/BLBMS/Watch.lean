import BLBMS.Install
/-! The supply invariant. An all-star path that reaches an older
column must pass through a head strictly before the original cut. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}



def Watch (b : Graph) (r l t n : Nat) := ∀ ⦃y⦄, y ∈ heads b t → y<n →
  ∀ ⦃i⦄, i<r → MeetsRoot b i y → ∃ z, z<l ∧ Ray b y r z true

theorem Watch.extend (q : Watch a r l t a.length) (s : Same a b a.length)
    (c : Form a) (p : Form b) : Watch b r l t a.length := by
  rintro y m h i v ⟨z,w⟩
  obtain ⟨x,f,k⟩ := q ((s.key.mem h).mpr m) h v ⟨_,s.symm.ray p w h⟩
  exact ⟨_,f,s.ray c k h⟩

theorem Bridge.screen_of (p : Bridge a b r l t m F) (s : Coherent b)
    (q : Watch b r l t m) : Screen a b r l t m F := by
  intro y g h i e w
  obtain ⟨z,k,f⟩ := q g h e w
  have U := f.targetHead s.toForm (p.right.col.head g)
  have H := f.finish.mem (f.finish.lt_end U).1
  have W := (p.saved.key.mem k).mpr H
  obtain ⟨D,_,R⟩ := p.prior W k
  exact ⟨_,W,k,s.partner_unique p.right.col D g R f⟩

theorem Spread.behind (p : Spread a b F) (h : IsCol a t) (s : ClearAt a t)
    (m : y ∈ heads b (F t)) : ∃ x, x ∈ heads a t ∧ y≤F x := by
  have e := p.col h
  have C := (p.clear h.bound).mpr s
  have A := C.peer e m p.result.toForm
  have B := p.band 0
  have w : ∃ z, Traced a 0 F z ∧ z ∈ heads b (F t) ∧ y≤z := by
    by_cases k : Traced a 0 F y
    · exact ⟨_,k,m,Nat.le_refl _⟩
    obtain ⟨_,_,_,z,v,g,f,_⟩ := B.missing (Nat.zero_le _) (head_within m).bound A k
    rw [owner_equal m] at g
    exact ⟨_,v,g,Nat.le_of_lt f⟩
  obtain ⟨_,⟨x,U,rfl⟩,g,l⟩ := w
  exact ⟨_,(p.mem U.2.1 h.bound).mp g,l⟩

theorem Coherent.front (s : Coherent a) (C : IsCol a t)
    (h : x ∈ heads a t) (k : y ∈ heads a t) (g : x≤y)
    (v : Ray a x i z true) (w : Ray a y r l c) (f : i≤r) :
    ∃ j, Ray a x r j true ∧ Ray a j i z true ∧ (j=l ∧ c=true ∨ slotLt r j l) := by
  rcases Nat.eq_or_lt_of_le g with rfl|d
  · obtain ⟨rfl,e⟩ := w.split_on s.toForm v f
    exact ⟨_,w,e,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨u,m,a,g⟩ := s.previous w C k h d
  obtain ⟨rfl,e⟩ := a.split_on s.toForm v f
  exact ⟨_,a,e,.inr (g.2 rfl)⟩

end BLBMS
