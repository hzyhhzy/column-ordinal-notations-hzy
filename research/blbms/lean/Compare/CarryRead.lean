import Compare.StarLift
/-! A cut may clear stars on its boundary, but every closed earlier block retains its possible readings. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


/-- The point numbered n is allowed to change. Only blocks strictly
before it are protected, including those ending exactly at n. -/
structure Keeps (a b : Graph) (n : Nat) : Prop extends Window a b n where
  gets : ∀ ⦃x p⦄, IsHead a x → past a x ≤ n → Decodes a x p → Decodes b x p

theorem Window.height (P : Window a b n) (l : r<n) :
    BLBMS.height a r=BLBMS.height b r := by unfold BLBMS.height;rw [P.vis l]

theorem Window.decode (P : Window a b n) (A : Form a) (e : IsHead a x) (l : x<n)
    (u : ∀ ⦃r y⦄, Ray a x r y true → Ray b x r y true) (h : Decodes a x p) :
    Decodes b x p := by
  obtain ⟨r,d,s⟩ := h
  have v := e.parent_lt A.scope
  have w := owner_le a x
  have g : r<n := by rcases s with rfl|⟨m,_⟩ <;> omega
  refine ⟨r,(P.height g).symm.trans d,?_⟩
  rw [←P.root l]
  rcases s with rfl|⟨m,y,R⟩
  · exact .inl rfl
  exact .inr ⟨m,y,u R⟩

theorem Same.keeps (A : Form a) (p : Same a b n) : Keeps a b n := by
  refine ⟨p.key,?_⟩
  intro x k e m
  have l := Nat.lt_of_lt_of_le (past_gt e.bound) m
  exact p.key.decode A e l (fun _ _ v => p.ray A v l)

theorem Clip.keeps (A : Form a) (p : Clip a b) (l : n<b.length) : Keeps a b n := by
  refine ⟨p.toWindow.down (Nat.le_of_lt l),?_⟩
  intro x k e m
  have q := Nat.lt_of_lt_of_le (past_gt e.bound) m
  apply (p.toWindow.down (Nat.le_of_lt l)).decode A e q
  intro r y v
  obtain ⟨f,F,_,R⟩ := p.path A v (Nat.lt_trans q l)
  exact R (Nat.lt_of_le_of_lt m l) ▸ F

theorem Keeps.down (p : Keeps a b n) (l : m≤n) : Keeps a b m :=
  ⟨p.toWindow.down l,fun _ _ e q => p.gets e (Nat.le_trans q l)⟩

theorem Keeps.append {e : Graph} (p : Keeps a b n) (q : Same b e n) (s : Form b) :
    Keeps a e n := by
  refine ⟨⟨p.left,q.right,fun _ l => (p.depth l).trans (q.key.depth l),
    fun _ l => (p.addr l).trans (q.key.addr l)⟩,?_⟩
  intro x k h z v
  have r := Nat.lt_of_lt_of_le (past_gt h.bound) z
  exact q.key.decode s (p.head r h) r (fun _ _ w => q.ray s w r) (p.gets h z v)

end BLBMS
