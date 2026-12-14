import Descent

namespace ZWr
variable {X : Col} {s : Feed} {a : Word} {p j D N : Nat}

/-- The table of column p has at most p entries. A local upper bound on
grades controls every source of a row, however often it was carried. -/
structure Fits (p : Nat) (X : Col) : Prop where
  pos : 1≤X.h
  size : X.tab.length≤p
  bound : ∃ D N, D≤p+1 ∧ Legal D N X

theorem Fits.upper (h : Fits p X) : X.h≤p+1 := by
  obtain ⟨_,_,bd,L⟩ := h.bound
  exact Nat.le_trans L.limit bd

theorem bound_back (lt : j<X.tab.length) (law : Legal D N X)
    (two : X.h=2) :
    let Y := back X.tab (X.tab.row j)
    Legal D N Y ∧ 1≤Y.h ∧ Y.tab.length≤X.tab.length+j := by
  have l := law.shape _ lt
  have size : (X.tab.row j).src.tab.length ≤ j := l.size
  have g : 1≤(X.tab.row j).src.h := Nat.le_trans (by decide : 1 ≤ 2) l.pos
  have src := law.prev lt
  have h : Legal D N (X.tab.row j).src ∧ 1≤(X.tab.row j).src.h ∧
      (X.tab.row j).src.tab.length ≤ X.tab.length+j := ⟨src,g,by omega⟩
  dsimp only [back]
  cases eq : (X.tab.row j).cut with
  | none => exact h
  | some r =>
    dsimp only
    split
    · rename_i fixed
      refine ⟨(pairing law two lt eq fixed).join_legal,g,?_⟩
      rw [join_tab,splice_len,Wire.base];omega
    · exact h

theorem Fits.supply (h : Fits p X) (high : 1<X.h) (k : Nat) :
    Fits (p+k) (ZWr.supply X k) := by
  obtain ⟨D,N,dp,L⟩ := h.bound
  have sz := h.size
  unfold ZWr.supply
  split
  · rename_i two
    have small : k%(X.tab.length+1)<X.tab.length+1 := Nat.mod_lt _ (by omega)
    have le := Nat.mod_le k (X.tab.length+1)
    split
    · exact ⟨Nat.le_refl _,Nat.zero_le _,1,0,by omega,legal_seed _ _ _ (by decide)⟩
    · rename_i r hr
      obtain ⟨l,q,b⟩ := bound_back (j:=r) (by omega) L two
      exact ⟨q,by omega,D,N,by omega,l⟩
  · exact ⟨by rw [branch_h];omega,by rw [branch_len];omega,D,N,by omega,
      legal_branch L (by omega) k⟩

def Bounded (s : Feed) (p : Nat) := ∀ k, Fits (p+k) (s k)

theorem Reads.bound (ok : Reads s a) (cap : Bounded s p) :
    ∀ i (it : i<a.length), Fits (p+i) a[i] := by
  induction ok generalizing p with
  | stop => simp
  | @next s a _ ih =>
    intro i it
    cases i with
    | zero => exact cap 0
    | succ i =>
      have new : Bounded (shift s) (p+1) := by
        intro j
        rw [show p+1+j=p+(j+1) by omega]
        exact cap (j+1)
      have q := ih new i (by simpa using it)
      rw [show p+1+i=p+i.succ by omega] at q
      exact q
  | down high _ ih =>
    exact ih (fun k => (cap 0).supply high k)

theorem bound_top : Bounded top 0 := by
  intro k
  exact ⟨by simp [top,seed],Nat.zero_le _,k+1,0,by omega,legal_seed _ _ _ (Nat.le_refl _)⟩

theorem Standard.bound (ok : Standard a) (i : Nat) (it : i<a.length) :
    Fits i a[i] := by
  simpa using ok.reads.bound bound_top i it

theorem width_bound (ok : Standard (a++[X])) : width X ≤ (a++[X]).length := by
  have last := ok.bound a.length (by simp)
  have fit : Fits a.length X := by simpa using last
  have h := fit.size
  simp only [List.length_append,List.length_cons,List.length_nil,width]
  split
  · omega
  · split <;> omega

theorem linear (ok : Standard (a++[X])) (n) :
    (fs (a++[X]) n).length ≤ a.length+n*(a++[X]).length := by
  rw [fs_len]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (width_bound ok)) _

end ZWr
