import BLBMS.Barrier
/-! A finished prefix of an actual completion, with its embedding. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool}

variable {a' b' u : Graph} {w : Nat} {G : Nat → Nat}
variable {δ : Nat}


structure Built (a b : Graph) (n : Nat) (G : Nat → Nat) : Prop
    extends Freeze a b G n where
  trace : Spread a b G
  done : Healthy b

theorem Built.make (p : Complete a b) (h : Healthy b) (s : Coherent a)
    (x : Same u a u.length) (v : Finished u) :
    ∃ G, Built a b u.length G := by
  obtain ⟨G,D,T⟩ := p.freeze s x v
  exact ⟨_,T,D,h⟩

structure Earlier (a b : Graph) (F G : Nat → Nat) (n : Nat) : Prop where
  same : Same a b a.length
  size : a.length=fence G n
  agree : ∀ ⦃x⦄, x<n → F x=G x

namespace Built
variable (P : Built a b n G)
include P

theorem full (s : a.length=n) : a=b := by
  have U := P.fence_eq
  have v := P.trace.at_end
  rw [s,U] at v
  exact graph_eq (s.symm ▸ P.same) (s.trans v)

theorem before (p : Same a a' a'.length) (k : n≤a'.length) (t : Safe a a'.length) :
    ∃ b' F, Built a' b' n F ∧ Earlier b' b F G a'.length := by
  let d := fence G a'.length
  have h := P.trace.shorter p.left
  have L : (b.take d).length=d := List.length_take.trans (Nat.min_eq_left h)
  have J := Same.cut b d
  obtain ⟨F,w,e⟩ := P.trace.slice p J L
  have g : n≤(b.take d).length := by rw [L]; exact Nat.le_trans k (P.trace.between _).1
  have s := P.trace.safe t p.left
  exact ⟨_,_,⟨⟨(p.symm.down k).trans (P.same.trans (J.down g)),
    fun _ x => (e (Nat.lt_of_lt_of_le x k)).trans (P.fixed x)⟩,w,
    P.done.1.take s h,(Clip.take _ _).finished P.done.2⟩,J.symm,L,e⟩

end Built
end BLBMS
