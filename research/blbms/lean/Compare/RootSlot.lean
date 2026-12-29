import Compare.PlaceOwner
import Compare.RetainedStrip
/-! Identify the exact scan data and the remaining forest at a physical root. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

variable {O : Ordinary} {c l δ e : Nat} {f σ : Nat → Nat}
open BTBMS.Closure
variable {C T : ColAddr}
variable {Z : Branch} {R I : List Column}
variable {sd : StopData} {rd : RootData}

def following (E : Forest) (rd : RootData) :=
  (E.forestAt rd.col.path).getD Tree.empty
def remainder (E : Forest) (rd : RootData) :=
  ((E.colAt rd.col).getD []).drop rd.cursor

structure RootSlot (E : Forest) (sd : StopData) (rd : RootData) (G : Column)
    (X : List Column) (d : Nat) : Prop where
  stage : rd.layer=d
  row : remainder E rd=G.drop rd.cursor
  next : (following E rd).cols.drop (rd.idx+1)=X
  owned : rd.owner=true ↔ X=[]
  position : stopAt sd.r G sd.t sd.Q=rd.cursor

theorem root_slot (e : stopData E=some sd) (h : rootData E=some rd)
    (m : sd.col.OnStack (Z.pt R)) (g : (Z.pt R).num 0=sd.r)
    (v : Branch.Origin E Z (R++G::X)) : RootSlot E sd rd G X Z.path.length := by
  obtain ⟨w,r,i,b,_,_,p,f⟩ := rootData_spec e h
  have u := ColAddr.onStack_inj 0 ((ColAddr.resolve_spec _ _ _ _).mp w).1 m (b.trans g.symm)
  rw [u] at r i f
  have a1 : E.forestAt (Z.pt R).path=some (.node (R++G::X)) := v.1
  refine ⟨r,by rw [remainder,u,v.expose];rfl,?_,?_,?_⟩
  · simp only [following,u,a1,Option.getD_some,Tree.cols,i]
    change (R++G::X).drop (R.length+1)=X
    simp
  · rw [f]
    simp [Tree.cols,Branch.pt,v.1]
  simp only [rootKeys,queryKeys,u,g,v.expose,Option.getD_some] at p
  exact p.symm

def Copies (O : Ordinary) (E : Forest) (sd : StopData) (rd : RootData) : Prop :=
  ∀ ⦃n⦄, (rd.owner=true → remainder E rd≠[]) → Installed O n 0 (ordZ E sd rd n)

theorem copies_of_step (f : ∀ ⦃n k B⦄, (rd.owner=true → remainder E rd≠[]) → k+1≤n →
    Installed O n (k+1) B →
    Installed O n k (ordStep sd rd (following E rd) (remainder E rd) (k+1) B)) :
    Copies O E sd rd := by
  intro n u
  exact installed_loop _ (fun _ _ => f u) (Nat.le_refl n) (.nil (d:=_) (t:=_))

#print axioms root_slot

end ScanRead
end BLBMS
