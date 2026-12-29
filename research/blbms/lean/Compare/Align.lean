import Compare.Response
import BTBMS.Plan.U2
/-! Compare the stack of literal prefixes with the occurrence-based active key system. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}

def Align (E : Forest) (C : ColAddr) (D : Stack) : Prop :=
  ∀ ⦃T⦄, C.OnStack T → ∀ ⦃W⦄, FiniteQ W →
    resp E (activeKeys_D7 E C) T W=answer D W (T.num 0)

def after (C : ColAddr) : ColAddr := ⟨C.path,C.col+1⟩
def inside (C : ColAddr) (i : Nat) : ColAddr := ⟨C.path++[(C.col,i)],0⟩
def root : ColAddr := ⟨[],0⟩

@[simp] theorem after_num : (after C).num 0=C.num 0+1 := by simp [after,ColAddr.num,Nat.add_assoc]
@[simp] theorem inside_num : (inside C k).num 0=C.num 0+1 := by
  simp [inside,ColAddr.num,List.sum_append,Nat.add_assoc]

theorem initial (E : Forest) : Align E root init := by
  intro T h
  exact False.elim (Nat.not_lt_zero _ (ColAddr.num_lt_of_onStack 0 h))

theorem Align.push_one (h : Align E C D) {Y : ColAddr}
    (a : Y.OnStack C) (n : Y.num 0=C.num 0+1)
    (g : ∀ T, C.OnStack T → T.container Y = T.container C)
    (b : ∀ ⦃W⦄, FiniteQ W →
      resp E (activeKeys_D7 E Y) C W=answer (push D (C.num 0) Q o) W (C.num 0)) :
    Align E Y (push D (C.num 0) Q o) := by
  intro T l W w
  have u := ColAddr.num_lt_of_onStack 0 l
  by_cases t : T.num 0=C.num 0
  · have v := ColAddr.onStack_inj 0 l a t
    subst T
    exact b w
  have q : T.num 0<C.num 0 := by omega
  have m := (ColAddr.onStack_iff_of_onStack 0 a q).mpr l
  have r := h m w
  unfold resp activeKeys_D7 answer at *
  rw [g T m,push_low q]
  exact r

theorem Align.next (h : Align E C D) (e : E.colAt C=some Q) :
    Align E (after C) (push D (C.num 0) Q none) := by
  refine h.push_one (.inr ⟨rfl,Nat.lt_succ_self _⟩) after_num (fun _ _ => rfl) ?_
  intro W w
  have a : C.container (after C)=none := container_self_G3 C
  simp only [resp,activeKeys_D7,a,actualKeys,e,Option.getD_some,answer,push_here]
  simp [keys,key]

theorem top_eq (w : FiniteQ W) (L : Query) : cursor (L++[⊤]) W=cursor L W := by
  apply cursor_eq_take_G3 (u:=L.length)
  · simp
  · exact cursor_snoc_top_le L W w.2
  exact cursor_le_length L W

theorem answer_cap (Q V : Column) (p : Nat) (H : Forest) {j : Nat} (u : j ≤ Q.length) :
    ((Q++(p,H)::V)[j]?).map Prod.fst = (Q[j]?.map Prod.fst).or (some p) := by
  rcases lt_or_eq_of_le u with l|rfl
  · rw [List.getElem?_append_left l,List.getElem?_eq_getElem l]
    rfl
  simp

theorem Align.child (h : Align E C D) (e : E.colAt C=some (U++(p,H)::V)) :
    Align E (inside C U.length) (push D (C.num 0) U (some p)) := by
  have a : (inside C U.length).OnStack C :=
    .inl ⟨C.path.length,C.col,U.length,by simp [inside],by simp [inside],le_rfl⟩
  refine h.push_one a inside_num (fun _ m => container_underCol_of_onStack m ⟨[(0,U.length)],0⟩) ?_
  intro W w
  have g : C.container (inside C U.length)=some ⟨C,U.length⟩ := by
    simp [ColAddr.container,inside]
  have l : (actualKeys E C).take U.length=keys (C.num 0) U := by
    simp [actualKeys,e,keys,key]
  simp only [resp,activeKeys_D7,g,l,e,Option.getD_some,answer,push_here,top_eq w]
  exact answer_cap _ _ _ _ (by simpa using cursor_le_length (keys (C.num 0) U) W)

end ScanRead
end BLBMS
