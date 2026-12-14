import Bottom
/-!
Only grades strictly between 2 and D use a membership test. Bundle k
collects the lower types for the value attached to a row of grade k+3.
The validity proof will never need a value of grade D or of grade 2.
-/
namespace ZWr

def Bundle : Nat → Type
 | 0 => Unit
 | k+1 => Bundle k × (Nat → Col → Bundle k → Prop)

abbrev Value (k : Nat) := Col → Bundle k → Prop
abbrev Env := (k : Nat) → Nat → Value k
def blank : Env := fun _ _ _ _ => False
def pull (α : Env) (f : Nat → Nat) : Env := fun k i => α k (f i)

def pack (T : Col) (α : Env) : (k : Nat) → Bundle k
 | 0 => ()
 | k+1 => (pack T α k,fun i =>
       if i<T.tab.length ∧ T.tab.grade i=k+3 then α k i else blank k i)

def Agree (n : Nat) (α β : Env) :=
   ∀ k i, i<n → α k i=β k i

variable {T X Y : Col} {α β : Env} {D N p a : Nat} {W : Tbl} {e : Wire}

theorem pack_congr (k : Nat)
    (s : ∀ l i, l<k → i<T.tab.length → T.tab.grade i=l+3 → α l i=β l i) :
    pack T α k=pack T β k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pack,pack]
    refine Prod.ext (ih fun l i lk ht => s l i (by omega) ht) ?_
    dsimp
    funext i
    split
    · rename_i h; exact s k i (by omega) h.1 h.2
    · rfl

theorem pack_reads (s : Agree T.tab.length α β) (k : Nat) :
    pack T α k = pack T β k :=
  pack_congr _ (fun l i _ ht _ => s l i ht)

def carry (e : Wire) (i : Nat) (α : Env) : Env :=
  pull α (undo e i)

namespace Pairing
variable (P : Pairing D N W e p)
include P

theorem transfer_pack {k} (ka : k+3≤e.base.grade p) :
    pack e.src (carry e p α) k = pack e.src (pull α e.f) k := by
  apply pack_congr
  change ∀ l i, l<k → i<e.base.length → e.base.grade i=l+3 →
     α l (undo e p i) = α l (e.f i)
  intro l i lk it g
  simp only [undo,if_pos it]
  split
  · rename_i hi; rw [P.fixes _ hi (by omega)]
  · rfl

theorem transfer_old : Agree p α (carry e p α) := by
  intro k i ip
  have h := P.left.1
  simp [carry,undo,pull,ip,show i<e.base.length by omega]

theorem transfer_all (f : Nat → Nat) :
    pull (carry e p α) (move e p ∘ f) = pull α f := by
  funext k i
  simp only [carry,pull,Function.comp_apply,P.retract]

end Pairing

abbrev Family (D : Nat) := Nat → Value (D-3)

/-- A wire is interpreted in the receiving table. A top test only fires
when the image is itself native. -/
structure Pass (D : Nat) (Q : Family D) (W : Tbl) (α : Env) (e : Wire) : Prop where
  good : Acc Child e.src
  mid : ∀ k i, Native e.base i → e.base.grade i=k+3 → k+3<D →
    α k (e.f i) e.src (pack e.src (pull α e.f) k)
  high : ∀ i, Native e.base i → e.base.grade i=D → Native W (e.f i) →
    e.f i=i ∧ Q (e.f i) e.src (pack e.src (pull α e.f) (D-3))

structure Ext (D N : Nat) (T Y : Col) (p a : Nat) : Prop where
  legal : Legal D N Y
  same : Y.h=T.h
  keep : Keeps T.tab Y.tab
  fresh : ∀ x, T.tab.length≤x → x<Y.tab.length → ¬Native Y.tab x
  scope : ∀ x, T.tab.length≤x → x<Y.tab.length →
    ∀ k, k<(Y.tab.row x).base.length →
      let y := (Y.tab.row x).f k
      y<p ∨ (y<T.tab.length ∧ T.tab.grade y<a) ∨ T.tab.length≤y

def Tail (D) (Q : Family D) (T Y : Col) (η : Env) :=
  ∀ x, T.tab.length≤x → x<Y.tab.length → Pass D Q Y.tab η (Y.tab.row x)

/-- The actual added rows obey exactly the access restrictions above. -/
theorem Pairing.ext (P : Pairing D N W e p) :
    Ext D N e.src (join W e p) p (e.base.grade p) := by
  refine ⟨P.join_legal,rfl,Keeps.cat _ _,?_,?_⟩
  · intro x xt lt
    change e.base.length ≤ x at xt
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le xt
    rw [join_tab,splice_len] at lt
    exact P.fresh _ (by omega)
  · intro x xt lt k _
    change e.base.length ≤ x at xt
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le xt
    rw [join_tab,splice_len] at lt
    have h : t<W.length := by omega
    simp only [join_tab,sp_right h,Wire.post_f]
    exact P.accessible_row _

end ZWr
