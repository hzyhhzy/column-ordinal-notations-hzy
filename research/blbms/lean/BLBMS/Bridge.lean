import BLBMS.BandCut
/-! Boundary of a prefix substitution. Roots earlier than the
shared column are kept literally. Earlier heads of the shared
column are represented by all-star partners. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}

variable {m d : Nat} {K L : Nat → Prop} {F : Nat → Nat}

variable {c : Bool} {P Q : Nat → Prop}


def MeetsRoot (a : Graph) (r x : Nat) :=
  ∃ y, Ray a x r y true

structure Bridge (a b : Graph) (r l t m : Nat) (F : Nat → Nat) : Prop where
  left : Opening a r l
  right : Opening b t m
  saved : Same a b l
  rise : r ≤ t
  early : ∀ ⦃x⦄, x<r → F x=x
  root : F r=t
  prior : ∀ ⦃x⦄, x ∈ heads a r → x<l →
    F x ∈ heads b t ∧ F x<m ∧ Ray b (F x) r x true
  line : ∀ ⦃x y⦄, x ∈ heads a r → y ∈ heads a r → x<y → y<l → F x<F y

def Screen (a b : Graph) (r l t m : Nat) (F : Nat → Nat) :=
  ∀ ⦃y⦄, y ∈ heads b t → y<m → ∀ ⦃i⦄, i<r → MeetsRoot b i y →
    ∃ x, x ∈ heads a r ∧ x<l ∧ F x=y

def SpecialCut (c : Bool) (l x : Nat) := c=true ∧ x=l
def Stayed (r l : Nat) (a : Graph) (K : Nat → Prop) (x : Nat) :=
  (Port a r l x ∧ x<l) ∨ K x

structure Stitch (a b : Graph) (r l t m : Nat)
    (K L : Nat → Prop) (F : Nat → Nat) (c : Bool) : Prop
    extends Bridge a b r l t m F, BandMap a l K b m L F where
  shift : ∀ ⦃x⦄, K x →
    (cell a x).depth + (cell b t).depth = (cell b (F x)).depth + (cell a r).depth
  goal : ∀ ⦃x⦄, K x → IsHead a x → ¬SpecialCut c l x →
    Stayed r l a K (dest a x) ∧ F (dest a x) = dest b (F x)
  screen : c=false → Screen a b r l t m F
  post : c=true → IsHead a l ∧ l ∈ heads a r ∧ past a l=a.length ∧
    ¬marked a l ∧ K l ∧ F l=m ∧ past b m=b.length
  initial : l < past a r → K l
  ends : l = past a r → m=past b t

theorem Relocate.bridge (v : Relocate a b r l t m d F) : Bridge a b r l t (l+m) F :=
  ⟨v.source,v.target,v.old,v.ahead,v.early,v.start,v.partners,v.ordered⟩

namespace Stitch
variable (S : Stitch a b r l t m K L F c)
include S

theorem left_form : Form a := S.src.form.toForm
theorem right_form : Form b := S.dst.form.toForm

theorem src_slot (u : Stayed r l a K x) : Port a r l x :=
  u.elim And.left fun h => .late (S.src.lo h)

theorem head_pos (u : Stayed r l a K x) (h : IsHead a x) :
    x < r ∨ (x ∈ heads a r ∧ x<l) ∨ K x := by
  rcases u with ⟨k,j⟩|t
  · exact (k.head h S.left.col).imp_right fun e =>
      .inl (e.resolve_right (Nat.not_le_of_lt j))
  exact .inr (.inr t)

theorem col_pos (u : Stayed r l a K x) (h : IsCol a x) :
    x < r ∨ x = r ∨ K x := by
  rcases u with ⟨k,j⟩|t
  · exact (k.slot S.left h).imp_right fun e =>
      .inl (e.resolve_right (Nat.not_le_of_lt j))
  exact .inr (.inr t)

theorem cut_sep (u : Stayed r l a K x) : l ≤ x ↔ K x :=
  ⟨fun t => u.resolve_left (fun h => Nat.not_lt_of_ge t h.2),fun g => S.src.lo g⟩

theorem old_small (u : Stayed r l a K x) (h : x<l) : F x<m := by
  have v := S.right.beginLt
  have w := S.rise
  rcases S.src_slot u with t|rfl|⟨a,p⟩|d
  · rw [S.early t]; omega
  · rw [S.root]; exact v
  · exact (S.prior a p).2.1
  omega

theorem strict_order (u : Stayed r l a K x) (v : Stayed r l a K y) (h : x<y) :
    F x<F y := by
  by_cases t : l ≤ y
  · have q := (S.cut_sep v).mp t
    rcases Nat.lt_or_ge x l with g|g
    · exact Nat.lt_of_lt_of_le (S.old_small u g) (S.dst.lo (S.image q))
    exact S.strict ((S.cut_sep u).mp g) q h
  have q := S.src_slot u
  have p := S.src_slot v
  have d := S.rise
  rcases p with c|rfl|⟨b,e⟩|w
  · rw [S.early (Nat.lt_trans h c),S.early c]; exact h
  · rw [S.early h,S.root]; omega
  · have f := (head_mem (S.prior b e).1).1
    rcases q with a|rfl|⟨a,_⟩|a
    · rw [S.early a]; omega
    · rw [S.root]; exact f
    · exact S.line a b h e
    omega
  omega

end Stitch
end BLBMS
