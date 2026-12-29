import Compare.Retain
import Compare.Ship
/-! A selected interval of one root column, with both bounds in physical coordinates. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


inductive Strip (a : Graph) (t : Nat) : Nat → Nat → Column → Prop where
  | nil {l h : Nat} : Strip a t l h []
  | cons {l h x p : Nat} {H : Forest} {Q : Column} (mem : x∈heads a t)
      (low : l≤x) (high : x<h) (addr : Decodes a x p) (body : BodyPick a x H)
      (tail : Strip a t (x+1) h Q) : Strip a t l h ((p,H)::Q)

theorem Strip.lower (u : Strip a t n h Q) (l : m≤n) : Strip a t m h Q := by
  cases u with
  | nil => exact .nil
  | cons e r k g f v => exact .cons e (l.trans r) k g f v

theorem Strip.read (u : Strip a t n h Q) (l : j<n) : PickHeads a t j Q := by
  induction u generalizing j with
  | nil => exact .nil
  | cons e r _ g f _ ih => exact .cons e (lt_of_lt_of_le l r) g f (ih (Nat.lt_succ_self _))

theorem Strip.mono (u : Strip a t n h Q) (l : h≤m) : Strip a t n m Q := by
  induction u with
  | nil => exact .nil
  | cons e r k g f _ ih => exact .cons e r (k.trans_le l) g f (ih l)

theorem Strip.close {a' : Graph} (u : Strip a t n h Q) (b : Keeps a a' i) (c : IsCol a t)
    (p : ∀ ⦃x⦄, x∈heads a t → x<h → past a x ≤ i) : Strip a' t n h Q := by
  induction u with
  | nil => exact .nil
  | cons e r k g f _ ih =>
    have v := p e k
    have E := c.head e
    exact .cons ((b.mem (lt_of_lt_of_le (past_gt E.bound) v)).mp e)
      r k (b.gets E v g) (b.body E v f) (ih p)

theorem lastIx_extend (a : Graph) (t : Nat) (U V : Column) :
    lastIx a t U≤lastIx a t (U++V) := by
  induction V using List.reverseRecOn with
  | nil => simp
  | append_singleton V y ih =>
    obtain ⟨r,J⟩ := y
    rw [←List.append_assoc,lastIx_snoc]
    apply ih.trans
    unfold index pick
    split
    · rename_i w
      classical
      exact (Nat.find_spec w).later.le
    exact le_rfl

theorem greedy_strip (u : PickHeads a t t (U++V++Q)) (bound : lastIx a t (U++V)<h) :
    Strip a t (lastIx a t U+1) h V := by
  induction V generalizing U with
  | nil => exact .nil
  | cons z V ih =>
    obtain ⟨p,H⟩ := z
    have e : U++(p,H)::V=U++[(p,H)]++V := by simp
    rw [e] at u bound
    have r := ih u bound
    rw [lastIx_snoc] at r
    rw [List.append_assoc,List.append_assoc,List.singleton_append] at u
    have m := representative u
    suffices index a t U p H<h from .cons m.mem m.later this m.addr m.body r
    have l := lastIx_extend a t (U++[(p,H)]) V
    rw [lastIx_snoc] at l
    exact l.trans_lt bound

#print axioms greedy_strip

end ScanRead
end BLBMS
