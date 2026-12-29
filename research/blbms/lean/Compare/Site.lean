import Compare.Branch
import Compare.Duplicates
/-! A location in an InL forest, carrying the legal and lexicographic context above it. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}

def PLt (X Y : List Column) := Tree.cmpCols compare X Y=.lt
def QLt (Q V : Column) := Tree.cmpCol compare Q V=.lt

theorem PLt.cons (h : PLt X Y) (Q : Column) : PLt (Q::X) (Q::Y) := by
  simp only [PLt,Tree.cmpCols,Tree.cmpCol_self,Ordering.eq_then]
  exact h

theorem QLt.higher (h : QLt U V) (X Y : List Column) : PLt (U::X) (V::Y) := by
  unfold QLt at h
  rw [PLt,Tree.cmpCols,h]
  rfl

theorem PLt.child (h : PLt I Y) (U V Q : Column) (p : Nat) :
    QLt (U++(p,.node I)::V) (U++(p,.node Y)::Q) := by
  unfold PLt at h
  rw [QLt,cmpCol_append_same,Tree.cmpCol,Nat.compare_eq_eq.2 rfl,Tree.cmp,h]
  rfl

theorem PLt.lt (h : PLt X Y) : (Tree.node X : Forest) < Tree.node Y := by
  change Tree.cmp compare _ _=.lt
  rwa [Tree.cmp]

theorem plt_of_lt (h : (Tree.node X : Forest) < Tree.node Y) : PLt X Y := by
  change Tree.cmp compare _ _=.lt at h
  rwa [Tree.cmp] at h

structure Site (B : Forest) (Z : Branch) (R X : List Column) (D : Stack) (o : Option Nat) : Prop where
  origin : Z.Origin B (R++X)
  owner : Owner (Z.pt R) o
  stack : Align B (Z.pt R) D
  safe : Secure D ((Z.pt R).num 0)
  good : LegalCols D ((Z.pt R).num 0) o X
  publish : ∀ ⦃Y⦄, LegalCols D ((Z.pt R).num 0) o Y → Legal (Z.out (R++Y))
  increasing : ∀ ⦃Y⦄, PLt X Y → B < Z.out (R++Y)

theorem begin_site (h : InL (.node X)) : Site (.node X) .top [] X init none :=
  ⟨Branch.origin_top X, owner_root, initial _,Secure.init,legal_of_inL h,
    fun _ q => q,fun _ q => q.lt⟩

theorem Site.next (h : Site B Z R (Q::X) D o) :
    Site B Z (R++[Q]) X (push D ((Z.pt R).num 0) Q none) o := by
  obtain ⟨v,w,g⟩ := h.good.first
  refine ⟨by simpa using h.origin,?_,?_,?_,?_,?_,?_⟩
  · rw [Branch.pt_next]; exact h.owner.after_col
  · rw [Branch.pt_next]; exact h.stack.next h.origin.expose
  · rw [Branch.pt_next,after_num]; exact h.safe.full w.sound
  · rwa [Branch.pt_next,after_num]
  · intro Y z
    rw [Branch.pt_next,after_num] at z
    simpa using h.publish (Y:=Q::Y) (.cons v w z)
  intro Y z
  simpa using h.increasing (z.cons Q)

theorem Site.child (h : Site B Z R ((U++(p,.node I)::V)::X) D o) :
    Site B (Z.down R U p) [] I (push D ((Z.pt R).num 0) U (some p)) (some ((Z.pt R).num 0)) := by
  obtain ⟨v,w,_⟩ := h.good.first
  obtain ⟨test,m,_⟩ := w.toward.first
  refine ⟨h.origin.child,owner_inside (C:=Z.pt R) (k:=U.length),h.stack.child h.origin.expose,?_,?_,?_,?_⟩
  · rw [Branch.pt_child,inside_num];exact h.safe.tip w.before.sound test
  · rw [Branch.pt_child,inside_num];exact m
  · intro Y z
    rw [Branch.pt_child,inside_num] at z
    change Legal (Z.out (R++[U++[(p,.node Y)]]))
    apply h.publish
    exact .cons v.swap (w.before.put (.cons test z .nil)) .nil
  intro Y z
  exact h.increasing ((z.child U V [] p).higher X [])

end ScanRead
end BLBMS
