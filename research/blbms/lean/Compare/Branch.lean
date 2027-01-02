import Compare.Risen
/-! An outer context closed immediately after the chosen position. It records the original occurrence as well as the resulting literal cap. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}

inductive Branch where
  | top
  | down (outer : Branch) (earlier : List Column) (left : Column) (parent : Nat)

namespace Branch
variable {Z : Branch} {R I : List Column}

def path : Branch → List (Nat × Nat)
  | .top => []
  | .down Z R U _ => Z.path++[(R.length,U.length)]

def out : Branch → List Column → Forest
  | .top, X => .node X
  | .down Z R U p, X => Z.out (R++[U++[(p,.node X)]])

def pt (Z : Branch) (R : List Column) : ColAddr := ⟨Z.path,R.length⟩

@[simp] theorem pt_next : Z.pt (R++[Q])=after (Z.pt R) := by simp [pt,after]
@[simp] theorem pt_child :
    (Z.down R U p).pt []=inside (Z.pt R) U.length := rfl

def Origin (B : Forest) (Z : Branch) (X : List Column) : Prop :=
  B.forestAt Z.path=some (.node X) ∧
  ∀ k p π j, litCapAux k p (Z.path++π) j B =
    Z.out (litCapAux k p π j (.node X)).cols

theorem origin_top (X : List Column) : Origin (.node X) .top X := by
  refine ⟨rfl,?_⟩
  intro k p π j
  simp only [path,List.nil_append,out]
  cases litCapAux k p π j (.node X)
  rfl

theorem Origin.expose (h : Origin B Z (R++Q::X)) : B.colAt (Z.pt R)=some Q := by
  simp [Tree.colAt,pt,h.1,Tree.cols]

theorem Origin.child (h : Origin B Z (R++(U++(p,.node I)::V)::X)) :
    Origin B (Z.down R U p) I := by
  constructor
  · change B.forestAt (EntryAddr.heightPath ⟨Z.pt R,U.length⟩)=some (.node I)
    rw [Tree.forestAt_heightPath,Tree.heightAt,at_entry h.expose]
    rfl
  intro k q π j
  rw [path,List.append_assoc,h.2]
  simp [litCapAux,Tree.cols,List.getD,out]
  cases litCapAux k q π j (.node I)
  rfl

theorem Origin.cap (h : Origin B Z (R++(U++V)::X)) (p : Nat) :
    litCap B (Z.pt R) U.length p =
      Z.out (R++[U++[(p,Tree.empty)]]) := by
  rw [litCap,litCapBody,if_pos (by simp [h.expose])]
  have a := h.2 U.length p [] R.length
  rw [List.append_nil] at a
  rw [pt]
  simp only
  rw [a]
  simp [litCapAux,List.getD,Tree.cols]

end Branch

end ScanRead
end BLBMS
