import Stability

namespace Columns
open Labels

/-- A finite ladder whose every pair carries all the first h row facts. -/
def Ladder (n h : Nat) (x : Points) : Prop :=
  ∀ i j, i<j → j≤n → ∀ r, r<h → R r (x i) (x j)

theorem ladder_to {a b : Label} (h n : Nat) (rel : ∀ r, r<h+n+1 → R r a b) :
    ∃ x : Points, x n=b ∧ Ladder n h x := by
  induction n generalizing a b with
  | zero =>
    refine ⟨fun _ => b,rfl,?_⟩
    intro i j ij jn
    omega
  | succ n ih =>
    have h0 := rel 0 (by omega)
    have rt := relation.mp (rel (h+n+1) (by omega))
    obtain ⟨y,_,_,keep⟩ := rt.2 1 (fun _ => a) (fun _ _ => order h0)
    obtain ⟨x,xa,L⟩ := ih (a:=y 0) (b:=a)
      (fun r hr => keep.tip r 0 (by omega) hr (rel r (by omega)))
    let z : Points := fun i => if i≤n then x i else b
    refine ⟨z,by simp [z, Nat.not_succ_le_self],?_⟩
    intro i j ij jn r hr
    have li : i≤n := by omega
    simp only [z,if_pos li]
    by_cases lj : j≤n
    · rw [if_pos lj]
      exact L i j ij lj r hr
    rw [if_neg lj]
    by_cases ii : i=n
    · rw [ii,xa]; exact rel r (by omega)
    have into := L i n (by omega) (Nat.le_refl _) r hr
    rw [xa] at into
    exact consecutive into (rel r (by omega))

abbrev Edges := Nat → Nat → Nat → Prop
def Bounded (n : Nat) (E : Edges) :=
  ∃ h, ∀ i r p, i<n → E i r p → p<i ∧ r<h

structure Painted (n : Nat) (E : Edges) (x : Points) : Prop where
  left : ∀ i r u, i<n → E i r u → u<i
  rise : ∀ i j, i<j → j<n → x i < x j
  carries : ∀ i r u, i<n → E i r u → R r (x u) (x i)

theorem paint {n E} (h : Bounded n E) : ∃ x, Painted n E x := by
  obtain ⟨m,H⟩ := h
  obtain ⟨a,b,allR⟩ := pair
  obtain ⟨x,_,L⟩ := ladder_to (a:=a) (b:=b) (m+1) n (fun r _ => allR r)
  refine ⟨x,fun i r u hi e => (H i r u hi e).1,?_,?_⟩
  · intro i j ij jn
    exact order (L i j ij (Nat.le_of_lt jn) 0 (by omega))
  · intro i r u hi e
    have p := H i r u hi e
    exact L u i p.1 (Nat.le_of_lt hi) r (Nat.lt_succ_of_lt p.2)

/-- Positions in [p,x] are copied to [x,2x-p]. The last position x holds
    a virtual right endpoint, later discarded. -/
def shift (p x i : Nat) := if i<p then i else x + (i-p)

theorem shift_rise {p x i j} (px : p<x) (ij : i<j) :
    shift p x i < shift p x j := by unfold shift; split <;> split <;> omega

theorem shifted {p x i} (lo : x≤i) : shift p x (p+(i-x)) = i := by
  unfold shift; split <;> omega

/-- One copy of a cut. We allow arbitrary deletion of edges. No
    standardness or nestedness of the parent lists is presupposed. -/
structure Insert (p x r : Nat) (E F : Edges) : Prop where
  left : p<x
  pivot : E x r p
  old : ∀ i k u, i<x → F i k u → E i k u
  seam : ∀ k u, F x k u → (k<r ∧ E x k u) ∨ E p k u
  body : ∀ i k v, p<i → i≤x → F (shift p x i) k v →
    ∃ u, E i k u ∧ v=shift p x u

def recolour (p x : Nat) (f g : Points) : Points :=
  fun i => if i<x then g i else f (p+(i-x))

theorem recolour_shift {x p} {f g : Points} (px : p<x) (fix : Fixed x f g (f p))
    (rise : ∀ i j, i<j → j<x+1 → f i < f j) {i : Nat} :
    recolour p x f g (shift p x i) = f i := by
  unfold shift recolour
  split
  · rename_i ip
    rw [if_pos (by omega)]
    exact fix i (by omega) (rise _ _ ip (by omega))
  · rw [if_neg (by omega)]
    congr 1; omega

theorem Insert.paint {p x r E F f} (S : Insert p x r E F)
    (A : Painted (x+1) E f) :
    ∃ h, Painted (shift p x x+1) F h ∧ h (shift p x x) = f x := by
  have px := S.left
  have pe := A.carries x r p (by omega) S.pivot
  obtain ⟨g,below,fix,keep⟩ := (relation.mp pe).2 x f
    (fun i hi => A.rise _ _ hi (Nat.lt_succ_self x))
  let h := recolour p x f g
  have same : ∀ i, h (shift p x i) = f i :=
    fun _ => recolour_shift px fix A.rise
  have orig : ∀ i, i<x → h i = g i := by
    intro i hi
    simp [h,recolour,hi]
  have front : h x = f p := by simpa [shift] using same p
  have last : shift p x x = x+(x-p) := if_neg (by omega)
  have edge : ∀ i k v, i<shift p x x+1 → F i k v →
      v<i ∧ R k (h v) (h i) := by
    intro i k v bound e
    by_cases hi : i<x
    · have old := S.old i k v hi e
      have vi := A.left _ _ _ (by omega) old
      rw [orig i hi,orig v (by omega)]
      exact ⟨vi,keep.row k v i (by omega) hi (A.carries _ _ _ (by omega) old)⟩
    by_cases ix : i=x
    · subst i
      rw [front]
      rcases S.seam k v e with ⟨kr,u⟩|u
      · have vx := A.left _ _ _ (by omega) u
        rw [orig v vx]
        exact ⟨vx,keep.tip k v vx kr (A.carries _ _ _ (by omega) u)⟩
      · have vp := A.left _ _ _ (by omega) u
        rw [orig v (by omega),fix _ (by omega) (A.rise _ _ vp (by omega))]
        exact ⟨by omega,A.carries _ _ _ (by omega) u⟩
    let j := p+(i-x)
    have pj : p<j := by unfold j; omega
    have jx : j≤x := by unfold j; omega
    have ji : shift p x j = i := shifted (by omega)
    rw [← ji] at e ⊢
    obtain ⟨u,uE,rfl⟩ := S.body j k v pj jx e
    rw [same,same]
    exact ⟨shift_rise px (A.left _ _ _ (by omega) uE), A.carries _ _ _ (by omega) uE⟩
  refine ⟨h,⟨fun i k u hi e => (edge _ _ _ hi e).1,?_,
    fun i k u hi e => (edge _ _ _ hi e).2⟩,same x⟩
  intro i j ij hj
  by_cases jx : j<x
  · rw [orig i (by omega), orig j jx]
    exact keep.lt i j (by omega) jx (A.rise _ _ ij (by omega))
  have tj : h j = f (p+(j-x)) := by simp [h,recolour,jx]
  rw [tj]
  by_cases ix : i<x
  · rw [orig _ ix]
    by_cases xj : j=x
    · simpa [xj] using below i ix
    · exact O.trans (below _ ix) (A.rise _ _ (by omega) (by omega))
  · simp only [h,recolour,if_neg ix]
    exact A.rise _ _ (by omega) (by omega)

end Columns
