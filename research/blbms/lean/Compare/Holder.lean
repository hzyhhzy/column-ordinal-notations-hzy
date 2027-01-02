import Compare.ClosedRead
import BLBMS.Healthy
import BLBMS.Descent
/-! Raw outputs with a reachable canonical representative. Earlier holders may also carry a cleared right branch. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


structure Holder (a : Graph) : Prop where
  ok : Healthy a
  tree : InTree (canon a)

structure Smaller (a b : Graph) : Prop extends Holder b where
  less : Less (canon b) (canon a)

def trimAt (a : Graph) (i : Nat) := norm (a.take i)

@[simp] theorem trimAt_size (a : Graph) (e : i≤a.length) : (trimAt a i).length=i := by
  simp [trimAt,e]

theorem trimAt_clip (a : Graph) (i : Nat) : Clip a (trimAt a i) :=
  (Clip.take a i).trans (norm_clip _)

theorem trimAt_canon (a : Graph) (e : i≤a.length) :
    canon (trimAt a i)=cut i a := by
  rw [(trimAt_clip a i).canon,trimAt_size a e]

theorem trimAt_prefix (a : Graph) (e : i≤a.length) :
    Prefix (canon (trimAt a i)) (canon a) :=
  ⟨i,(cut_canon _ _).trans (trimAt_canon a e).symm⟩

theorem Holder.trim (s : Holder a) (e : i≤a.length) : Holder (trimAt a i) :=
  ⟨s.ok.cut _,s.tree.sub ((trimAt_prefix a e).reachable (canon_idem _))⟩

theorem Holder.short (s : Holder a) (l : i<a.length) : Smaller a (trimAt a i) :=
  ⟨s.trim (Nat.le_of_lt l),(trimAt_prefix a (Nat.le_of_lt l)).less
    (by rw [length_canon,trimAt_size a (Nat.le_of_lt l),length_canon];exact l)⟩

theorem Holder.before (s : Holder a) (e : i≤a.length) (q : Smaller (trimAt a i) b) :
    Smaller a b := by
  rcases Nat.eq_or_lt_of_le e with rfl|l
  · have u := q.less
    rw [trimAt_canon a (Nat.le_refl _),cut,List.take_length] at u
    exact ⟨q.toHolder,u⟩
  exact ⟨q.toHolder,q.less.trans (s.short l).less⟩

theorem Holder.child (s : Holder a) (h : Healthy b) (e : Next (canon a) i (canon b)) :
    Smaller a b := ⟨⟨h,s.tree.down (.inl ⟨i,e⟩)⟩,e.decreases⟩

theorem trimAt_keeps (s : Form a) (e : i<a.length) : Keeps a (trimAt a (i+1)) i :=
  (trimAt_clip a _).keeps s (by rw [trimAt_size a e];omega)

/-- Only when a selected address differs from the physical address do we
need the ordinary step on a bare star. The entire old prefix is available. -/
def Retrieve (a : Graph) : Prop :=
  ∀ ⦃i p H⦄, IsHead a i → Decodes a i p → (cell a i).addr≠p → BodyPick a i H →
  ∃ b, Smaller a b ∧ Keeps a b i ∧ i ∈ heads b (owner a i) ∧
    Decodes b i p ∧ BodyPick b i H

/-- The parent proof can always reattach the earlier selected material
to a replacement satisfying P. -/
def ReadPin (a : Graph) (n : Nat) (P : Graph → Prop) : Prop :=
  ∀ ⦃b k⦄, Smaller a b → n≤k → Keeps a b k → P b → False

theorem ReadPin.tighter {P Q : Graph → Prop} (p : ReadPin a n P)
    (l : n≤m) (h : ∀ ⦃b⦄, Smaller a b → Keeps a b m → Q b → P b) :
    ReadPin a m Q :=
  fun _ _ s e v w => p s (Nat.le_trans l e) v (h s (v.down e) w)

end BLBMS
