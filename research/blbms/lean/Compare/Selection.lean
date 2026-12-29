import Compare.ReopenBody
import BTBMS.Expansion
/-! Reading an ordinary BTBMS tree from a completed BLBMS graph. Columns form a prefix at each level. Heads form an arbitrary ordered subsequence. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


def Decodes (a : Graph) (x p : Nat) : Prop :=
  ∃ r, height a r = p ∧ (parent a x=r ∨ r < parent a x ∧ ∃ y, Ray a x r y true)

mutual
inductive PickCols (a : Graph) : Nat → Nat → List Column → Prop
  | nil {d t : Nat} : PickCols a d t []
  | cons {d t : Nat} {Q : Column} {X : List Column} (col : IsCol a t) (level : (cell a t).depth=d)
    (part : PickHeads a t t Q) (rest : PickCols a d (past a t) X) :
    PickCols a d t (Q::X)
inductive PickHeads (a : Graph) : Nat → Nat → Column → Prop
  | nil {t j : Nat} : PickHeads a t j []
  | cons {t j i p : Nat} {H : Forest} {Q : Column} (here : i ∈ heads a t) (gt : j<i) (get : Decodes a i p)
    (body : PickCols a ((cell a i).depth+1) (i+1) (Tree.cols H)) (rest : PickHeads a t i Q) :
    PickHeads a t j ((p,H)::Q)
end

def Picks (a : Graph) (H : Forest) := PickCols a 0 0 H.cols
def BodyPick (a : Graph) (i : Nat) (H : Forest) :=
  PickCols a ((cell a i).depth+1) (i+1) H.cols

theorem PickHeads.lower (q : PickHeads a t j Q) (l : i≤j) : PickHeads a t i Q := by
  cases q with
  | nil => exact .nil
  | cons e p r g u => exact .cons e (Nat.lt_of_le_of_lt l p) r g u

theorem Decodes.direct (s : inScope a) (e : IsHead a x) : Decodes a x (cell a x).addr :=
  ⟨_,(root_address s e.bound e.kind).2,.inl rfl⟩

theorem Decodes.parentOf (s : Form a) (e : IsHead a x) (q : Decodes a x p) :
    ∃ r, r ∈ visible a (owner a x) ∧ height a r=p ∧ ∃ y o, Ray a x r y o := by
  obtain ⟨r,T,V⟩ := q
  rcases V with rfl|⟨l,y,u⟩
  · exact ⟨_,(root_address s.scope e.bound e.kind).1,T,_,_,.direct s e⟩
  exact ⟨r,e.site_eq ▸ (u.origin s).resolve_left fun t => by
    rw [e.site_eq] at t
    have := e.parent_lt s.scope
    omega,T,y,true,u⟩

theorem Decodes.of_star (s : Form a) (H : IsHead a x) (q : Ray a x r y true)
    (l : r < owner a x) : Decodes a x (height a r) := by
  have j : site a x ≠ r := by rw [H.site_eq];omega
  have d := (q.strong j).2.2
  rcases Ray.below_parent s H d with e|e
  · exact ⟨_,rfl,.inl e⟩
  exact ⟨_,rfl,.inr ⟨(visible_mem.mp e).1,y,q⟩⟩

theorem Decodes.plain (s : inScope a) (H : IsHead a x) (m : ¬marked a x) (q : Decodes a x p) :
    (cell a x).addr=p := by
  obtain ⟨r,V,U⟩ := q
  rcases U with rfl|⟨l,y,u⟩
  · exact (root_address s H.bound H.kind).2.symm.trans V
  exact (m (u.strong (by rw [H.site_eq];have := H.parent_lt s;omega)).2.1).elim

theorem PickCols.first (p : PickCols a d t (Q::X)) :
    IsCol a t ∧ (cell a t).depth=d ∧ PickHeads a t t Q ∧ PickCols a d (past a t) X := by
  cases p with | cons u v w q => exact ⟨u,v,w,q⟩

theorem PickHeads.first (p' : PickHeads a t j ((p,H)::Q)) :
    ∃ i, i ∈ heads a t ∧ j<i ∧ Decodes a i p ∧ BodyPick a i H ∧ PickHeads a t i Q := by
  cases p' with | cons u v w q r => exact ⟨_,u,v,w,q,r⟩

theorem map_cols (σ : Nat → Nat) (H : Forest) : (Tree.map σ H).cols=Tree.mapCols σ H.cols := by
  cases H;rfl

end BLBMS
