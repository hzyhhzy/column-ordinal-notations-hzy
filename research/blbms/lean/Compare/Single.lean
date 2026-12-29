import Compare.Traverse
/-! An actual internal test which visits its host is bounded by one letter, even if the host entry occurs late in a long column. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}
variable {e : EntryAddr}

def cap (E : Forest) (e : EntryAddr) : Query :=
  [key (e.col.num 0) ((E.heightAt e).getD Tree.empty)]

def Returns (E : Forest) (e : EntryAddr) (C : ColAddr) (k : Nat) : Prop :=
  (parents E C)[k]?=some (e.col.num 0) → boundary (actualKeys E C) k < cap E e

def Arrives (E : Forest) (e : EntryAddr) (C : ColAddr) (k : Nat) : Prop :=
  Scan.Path E (actualKeys E) C (cutQuery (actualKeys E C) k) (cutStart E C k) (e.col.num 0) →
    cutQuery (actualKeys E C) k < cap E e

theorem arrives (v : CondV E) (c : e.Contains C) (u : k≤(parents E C).length)
    (older : ∀ T∈E.colAddrs, e.Contains T → T.num 0<C.num 0 → ∀ i, Returns E e T i)
    (last : ∀ i, k=i+1 → Returns E e C i) : Arrives E e C k := by
  intro h
  rcases Relation.ReflTransGen.cases_tail h with b|⟨x,_,hop⟩
  · cases k with
    | zero => exact List.nil_lt_cons _ _
    | succ k =>
      have r : k<(parents E C).length := u
      simp [cutStart,List.getElem?_eq_getElem r] at b
      exact last k rfl ((List.getElem?_eq_getElem r).trans (congrArg some b.symm))
  have low := edge_lt v hop
  obtain ⟨T,g,t⟩ := hop
  have z := EntryAddr.contains_of_resolve c g low
  rw [Scan.resp_eq_parents] at t
  have l := ColAddr.resolve_lt g
  rw [←ColAddr.resolve_num g] at l
  have b := older T (mem_colAddrs_of_parents t) z l _ t
  have r := (List.getElem?_eq_some_iff.mp t).1
  rw [show (parents E T).length=(actualKeys E T).length by simp [parents,actualKeys]] at r
  exact ((cursor_spec _ _ (cutQuery_noninc _ _)).2 r).trans b

theorem returns (g : InL E) (m : e∈E.entryAddrs) (h : C∈E.colAddrs) (c : e.Contains C)
    (v : Arrives E e C k) : Returns E e C k := by
  intro eq
  have b := v (g.2.2.2.1 C h k _ eq)
  rw [parents_getElem?,Option.map_eq_some_iff] at eq
  obtain ⟨⟨q,H⟩,w,a⟩ := eq
  change q=e.col.num 0 at a
  subst q
  have t := g.2.2.2.2 e m ⟨C,k⟩ ((Tree.mem_entryAddrs_iff _ _).mpr (by rw [w];rfl))
    (isOwnerReturn_of_parent c w)
  simp [Tree.heightAt,w] at t
  obtain ⟨Q,u,j⟩ := Tree.colAt_of_entryAt w
  obtain ⟨l,i⟩ := List.getElem?_eq_some_iff.mp j
  have p : k<(actualKeys E C).length := by simpa [actualKeys,u]
  have z : (actualKeys E C)[k] < key (e.col.num 0) ((E.heightAt e).getD Tree.empty) := by
    simpa [actualKeys,u,i,key,Tree.heightAt] using t
  exact boundary_lt_of_cut (ksa:=cap E e) (u:=0) p (by simp [cap]) b z

theorem single_limit (g : InL E) (m : e∈E.entryAddrs) (h : C∈E.colAddrs)
    (c : e.Contains C) (u : k≤(parents E C).length) : Arrives E e C k := by
  suffices ∀ n, ∀ T∈E.colAddrs, T.num 0=n → e.Contains T →
      ∀ j≤(parents E T).length, Arrives E e T j from this _ C h rfl c k u
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T t b r j
    induction j with
    | zero =>
      intro _ _
      exact List.nil_lt_cons _ _
    | succ j hj =>
      intro l
      refine arrives g.1 r l ?_ ?_
      · intro A w p s i d
        have q := (List.getElem?_eq_some_iff.mp d).1
        exact returns g m w p (ih _ (s.trans_eq b) _ w rfl p i q.le) d
      intro i a
      cases a
      exact returns g m t r (hj (Nat.le_of_succ_le l))

#print axioms single_limit

end ScanRead
end BLBMS
