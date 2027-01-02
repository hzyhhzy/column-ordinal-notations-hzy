import Compare.Subcore
/-! Restriction of a paired core at one of its unmarked entries. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

def TaggedBy (K : Nat → Prop) (f : Nat → Nat) : Rel := fun x y => K x ∧ f x=y

namespace Parallel
variable (p : Parallel a h b k f R) (s : Form a) (S : Form b)
include p s S

theorem owner_eq (w : Core a h x) (e : IsHead a x) :
    owner b (f x)=f (owner a x) :=
  owner_equal ((p.head_mem_iff s S (w.column s e p.left) w).mpr (e.at_owner s.scope))

theorem subtree (w : Core a h x) (e : IsHead a x) (m : ¬marked a x)
    (v : Core a x y) : Core b (f x) (f y) := by
  have q := v.inside (w.face s) m
  exact (p.image q).outer S (p.head S w e) ((p.image w).region S)
    ((p.within_iff s S w q).mpr (v.region s))

theorem subpair (w : Core a h x) (e : IsHead a x) (m : ¬marked a x)
    (H : ∀ ⦃i⦄, Core a h i → i≤x → g i=f i)
    (I : ∀ ⦃i⦄, Core a h i → i≤x → K i)
    (O : ∀ ⦃i j⦄, R i j → i≤h → TaggedBy K g i j) :
    Iso a x b (f x) (TaggedBy K g) := by
  have X := p.head S w e
  have M := mt (p.mark w).mpr m
  have lift {i} (u : Core a x i) := u.inside (w.face s) m
  have bd {i} (u : Core a x i) (E : IsHead a i) :
      dest a i ≤ x ↔ dest b (f i) ≤ f x := by
    have V := lift u
    rcases Nat.lt_or_ge h (dest a i) with z|z
    · rw [←p.edge V E z,p.leq (V.next E z) w]
    have := (w.region s).1
    have := ((p.image w).region S).1
    have := (p.bound V E).mp z
    omega
  refine ⟨f,e,X,fun _ => p.subtree s S w e m,?_,
    fun _ _ u v => p.strict (lift u) (lift v),?_,
    fun _ u => p.kind (lift u),fun _ u => p.mark (lift u),fun _ => bd,?_,?_⟩
  · intro j J
    obtain ⟨i,g,rfl⟩ := p.onto (J.inside ((p.image w).face S) M)
    exact ⟨i,g.outer s e (w.region s) ((p.within_iff s S w g).mp (J.region S)),rfl⟩
  · intro i u
    have := p.depth w
    have := p.depth (lift u)
    omega
  · intro i u g z
    exact p.edge (lift u) g (Nat.lt_trans (w.region s).1 z)
  intro i u E z
  rcases Nat.lt_or_ge h (dest a i) with j|j
  · have V := lift u
    have J := V.next E j
    exact ⟨I J z,(H J z).trans (p.edge V E j)⟩
  exact O (p.outer (lift u) E j) j

end Parallel
end BLBMS
