import Compare.TraversePath
/-! The prefix ledger persists under both kinds of stack extension. Earlier active entries continue to cover the new column. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


theorem inside_now (e : IsHead a x) (c : IsCol a (x+1))
    (d : (cell a (x+1)).depth=(cell a x).depth+1) : x+1<past a x := by
  have z := past_gt e.bound
  by_contra! h
  have f : past a x=x+1 := by omega
  have v := past_depth (show past a x<a.length by rw [f];exact c.bound)
  rw [f] at v;omega

theorem still_active (t' : IsCol a t) (s : IsCol a y) (v : r∈visible a t)
    (m : x∈heads a r) (b : t<past a x)
    (l : y≤past a t) (d : (cell a t).depth≤(cell a y).depth) : y<past a x := by
  by_contra! h
  have k := (head_within m).bound
  obtain ⟨u,_,w⟩ := head_mem m
  rcases lt_trichotomy x t with p|p|p
  · have V : Within a x t := ⟨p,b⟩
    have z := V.nested
    have j : past a x=y := by omega
    have q := past_depth (show past a x<a.length by rw [j];exact s.bound)
    rw [j] at q
    have := V.depth
    omega
  · subst x;exact t'.not_head ((show Seen a t (height a r) r from ⟨v,rfl⟩).col t' |>.head m)
  have G := past_gap (visible_mem.mp v).1 (Nat.lt_trans p (head_mem m).2.1)
  have := past_min p k (by omega)
  have := past_gt k
  omega

theorem Bank.push_to (B : Bank a E D t) (c : IsCol a y) (e : Appends a t y)
    (l : y≤past a t) (d : (cell a t).depth≤(cell a y).depth)
    (J : Record a E D t Q) (z : Secure (push D (height a t) Q o) (height a t+1))
    (r : ∀ ⦃p⦄, o=some p → ∃ i, i∈heads a t ∧ y<past a i ∧ Decodes a i p) :
    Bank a E (push D (height a t) Q o) y := by
  have f := e.succ
  have K := SameLow.more (height a t) D Q o
  refine ⟨B.ok,B.legal,c,by rwa [f],?_,?_⟩
  · intro x v
    rw [e,List.mem_append,List.mem_singleton] at v
    rcases v with v|rfl
    · have u : height a x<height a t := visible_lt v
      rw [push_low u]
      exact (B.row v).change (K.short u.le) (z.down (by omega))
    rw [push_here]
    exact J.change K (z.down (Nat.le_succ _))
  intro x p v b
  rw [e,List.mem_append,List.mem_singleton] at v
  rcases v with v|rfl
  · rw [push_low (show height a x<height a t from visible_lt v)] at b
    obtain ⟨i,m,h,u⟩ := B.tip v b
    exact ⟨i,m,still_active B.col c v m h l d,u⟩
  rw [push_here] at b
  exact r b

theorem Bank.next (B : Bank a E D t) (J : Record a E D t Q) (z : Sound D (height a t) Q)
    (c : IsCol a (past a t)) (d : (cell a (past a t)).depth=(cell a t).depth) :
    Bank a E (push D (height a t) Q none) (past a t) :=
  B.push_to c (Appends.side B.col c rfl d.symm) le_rfl d.ge J (B.safe.full z) (by simp)

theorem Bank.child (B : Bank a E D t) (J : Record a E D t Q) (z : Sound D (height a t) Q)
    (q : Pass D (height a t) Q p) (m : x∈heads a t) (u : Decodes a x p)
    (c : IsCol a (x+1)) (d : (cell a (x+1)).depth=(cell a x).depth+1) :
    Bank a E (push D (height a t) Q (some p)) (x+1) := by
  have a' := Appends.first B.ok.1.scope (B.col.head m) c d
  rw [owner_equal m] at a'
  refine B.push_to c a' (head_mem m).2.1 ?_ J (B.safe.tip z q) ?_
  · rw [d,(head_mem m).2.2];omega
  intro s h
  cases h
  exact ⟨x,m,inside_now (B.col.head m) c d,u⟩

theorem Bank.root (S : Healthy a) (g : InL E) (v : IsCol a 0) : Bank a E init 0 :=
  ⟨S,g,v,by simp [Secure,height,visible],
    fun _ m => False.elim (Nat.not_lt_zero _ (visible_mem.mp m).1),
    fun _ _ m => False.elim (Nat.not_lt_zero _ (visible_mem.mp m).1)⟩

#print axioms Bank.child

end ScanRead
end BLBMS
