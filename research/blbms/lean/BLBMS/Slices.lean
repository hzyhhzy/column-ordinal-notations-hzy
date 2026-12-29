import BLBMS.ReduceBand
/-! The two concrete restrictions needed at earlier events. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


namespace Stitch
variable (S : Stitch a b r l t m K L F c)
include S

variable {a' b' : Graph} {o : Bool}

theorem through (p : Same a a' a'.length) (q : Same b b' b'.length)
    (h : l ≤ m) (k : K i) (u : a'.length=EdgeAt a o i)
    (v : b'.length=EdgeAt b o (F i)) :
    Stitch a' b' r l t m (fun x => K x ∧ x<a'.length) (fun y => L y ∧ y<b'.length) F c := by
  have A := S.src.lo k
  have B := S.dst.lo (S.image k)
  have H := past_gt (S.src.bound k)
  have J := past_gt (S.dst.bound (S.image k))
  have C : l<a'.length := by rw [u]; unfold EdgeAt; split <;> omega
  have E : m<b'.length := by rw [v]; unfold EdgeAt; split <;> omega
  exact S.shorten p q (Nat.le_of_lt C) (Nat.le_of_lt E) h
    (S.cut p q k u v) (fun _ => C) (by omega)

theorem at_close (p : Same a a' a'.length) (q : Same b b' b'.length)
    (h : l ≤ m) (v : l=past a r) (u : a'.length=l) (w : b'.length=m) :
    Stitch a' b' r l t m (fun x => K x ∧ x<a'.length) (fun y => L y ∧ y<b'.length) F c := by
  apply S.shorten p q (by omega) (by omega) h _ (by omega) (by omega)
  have X : ∀ ⦃x⦄, K x → ¬x<a'.length := fun _ k => by have := S.src.lo k; omega
  have Y : ∀ ⦃x⦄, L x → ¬x<b'.length := fun _ k => by have := S.dst.lo k; omega
  let Z : ∀ {A : Graph} {d : Nat} {I : Nat → Prop}, Coherent A → A.length=d →
      (∀ ⦃x⦄, I x → ¬x<A.length) → Band A d (fun x => I x ∧ x<A.length) :=
    fun {A d I} s e f => ⟨s,fun _ h => (f h.1 h.2).elim,fun _ h => h.2,
      fun _ h => (f h.1 h.2).elim,fun _ l t => (Nat.not_lt_of_ge (e.symm ▸ l) t).elim⟩
  exact ⟨Z (p.clip.coherent S.src.form) u X,Z (q.clip.coherent S.dst.form) w Y,
    fun _ g => (X g.1 g.2).elim,fun _ g => (Y g.1 g.2).elim,
    fun _ _ g => (X g.1 g.2).elim,fun _ g => (X g.1 g.2).elim,fun _ g => (X g.1 g.2).elim,
    fun _ _ g => (X g.1 g.2).elim⟩

#print axioms Stitch.through

end Stitch
end BLBMS
