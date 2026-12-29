import Compare.Prune
/-! A last active test above an existing column gives a readable InL forest with an ordinary last step. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}

def Risen (a : Graph) (B : Forest) : Prop :=
  ∃ E, Picks a E ∧ InL E ∧ B<E ∧ stepKind E=some .ordinary

def Owner (C : ColAddr) (o : Option Nat) :=
  ∀ π i j, C.path=π++[(i,j)] → o=some (ColAddr.num 0 ⟨π,i⟩)

theorem Owner.after_col (h : Owner C o) : Owner (after C) o := h

theorem owner_root : Owner root none := by simp [Owner,root]

theorem owner_inside : Owner (inside C k) (some (C.num 0)) := by
  intro π i j h
  simp [inside] at h
  simp [ColAddr.num,←h.1,←h.2.1]

theorem Owner.floor (u : Owner C o) (b : Begins o (U++(p,H)::V))
    (h : U.length=0) (π : List (Nat × Nat)) (i j : Nat) (l : C.path=π++[(i,j)]) :
    ColAddr.num 0 ⟨π,i⟩≤p := by
  obtain ⟨q,J,G,r,z⟩ := b _ (u _ _ _ l)
  simp [List.length_eq_zero_iff.mp h] at r
  exact r.1.1.symm ▸ z

def Higher (p : Nat) : Column → Prop
  | [] => True
  | (q,_)::_ => q<p

theorem upward (e : B.colAt C=some (U++Q)) (u : Higher p Q) :
    IsUpward B C U.length p := by
  rw [IsUpward,e]
  cases Q with
  | nil => simp
  | cons y Q =>
    rcases y with ⟨q,H⟩
    simp
    exact u

theorem risen (g : IsStd B) (z : Align B C D) (S : Secure D (C.num 0))
    (o' : Owner C o) (e : B.colAt C=some (U++Q)) (u : Higher p Q)
    (b : Begins o (U++(p,H)::V)) (t : Pass D (C.num 0) U p)
    (v : Picks a (litCap B C U.length p)) : Risen a B := by
  have l := std_inL g
  have up := upward e u
  have m := (Tree.mem_colAddrs_iff B C).2 (by simp [e])
  have k : U.length≤(parents B C).length := by simp [parents,e]
  have v' := condV_litCap_D7 l.1 m k t.1
  have i' := condI_litCap_D7 l.2.1 m k (p:=p) (o'.floor b)
  have a' := condAK_litCap_D7 l up (z.cap e S l t)
  obtain ⟨w,h,j,r,_,T,hT,q⟩ := repair l (std_condP g) up v' i' a'
  have d : Picks a w.H := read_cap w (by rwa [h,j,r])
  have l' : InL w.H := w.inL
  rw [q] at d l'
  exact ⟨_,d,l',lt_litCap hT,litCap_ordinary l.2.1 hT l'.1 l'.2.1⟩

#print axioms risen

end ScanRead
end BLBMS
