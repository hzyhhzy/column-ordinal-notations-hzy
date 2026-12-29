import BLBMS.Expansion
/-! A single insertion commutes with a cut strictly to its right. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}


theorem Widen.slice (v : Widen a b i w) (p : Same a a' a'.length) (q : Same b b' b'.length)
    (e : i<a'.length) (d : b'.length=a'.length+w) : Widen a' b' i w := by
  have A := p.clip.coherent v.source
  have B := q.clip.coherent v.target
  have J : i<b'.length := by omega
  have g {x} (h : x<a'.length) : leap i w x < b'.length := by unfold leap; split <;> omega
  have H {x} (m : IsHead a' x) : IsHead a x := p.symm.key.head m.bound m
  have f : Same a' b' i := (p.symm.down (Nat.le_of_lt e)).trans
    (v.fixed.trans (q.down (Nat.le_of_lt J)))
  have U : Window a' b' (i+1) := by
    refine ⟨e,J,?_,?_⟩
    · intro x k
      rw [←p.key.depth (Nat.lt_of_lt_of_le k e),←q.key.depth (Nat.lt_of_lt_of_le k J),v.win.depth k]
    intro x k
    rw [←p.key.addr (Nat.lt_of_lt_of_le k e),←q.key.addr (Nat.lt_of_lt_of_le k J),v.win.addr k]
  refine ⟨⟨A.toForm,p.key.head e v.head,v.width,d,f,?_,?_,?_,?_,?_,?_,?_⟩,
    A,B,U,(q.mark J).mp v.fresh,?_⟩
  · intro x k; rw [←p.key.depth k,←q.key.depth (g k),v.depth (Nat.lt_of_lt_of_le k p.left)]
  · rw [←p.key.depth e,←q.key.depth J,v.start]
  · intro x k l; rw [←p.key.depth e,←q.key.depth (by omega : x<b'.length)]; exact v.high k l
  · intro x k; rw [←p.key.addr k.bound,←q.key.addr (g k.bound),v.name (H k)]
  · intro x k; rw [←p.eq k.bound,←q.eq (g k.bound),v.mark (H k)]
  · intro x k; rw [←p.dest k.bound,←q.dest (g k.bound),v.goal (H k)]
  · intro x k; exact B.plain (q.key.col (g k.bound) (v.col (p.symm.key.col k.bound k)))
  intro x k
  rw [←p.key.root e]
  rw [←p.key.own e] at k
  obtain ⟨z,t⟩ := v.loose (p.key.next e k)
  exact ⟨_,p.ray v.form t (Nat.lt_trans k.2.2.1 e)⟩

end BLBMS
