import Bound.Complete

namespace BLBMS

def witnessAt (i : ℕ) (x : Graph × Graph) : Prop :=
  key (x.1.take i) = key (x.2.take i) ∧
    (i = x.1.length ∨ (i < x.1.length ∧
      precedes ((cell x.1 i).depth, (cell x.1 i).addr)
        ((cell x.2 i).depth, (cell x.2 i).addr)))

theorem compare_iff (a b : Graph) :
    Less a b ↔ ∃ i < b.length, witnessAt i (a,b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [Less,key]
    | cons y b =>
      constructor
      · exact fun _ => ⟨0,Nat.succ_pos _,rfl,.inl rfl⟩
      exact fun _ => .nil
  | cons x a ih =>
    cases b with
    | nil => simp [Less,key]
    | cons y b =>
      change List.Lex precedes ((x.depth,x.addr) :: key a) ((y.depth,y.addr) :: key b) ↔ _
      rw [List.cons_lex_cons_iff]
      have h (i : ℕ) : witnessAt (i+1) (x::a,y::b) ↔
          (x.depth,x.addr) = (y.depth,y.addr) ∧ witnessAt i (a,b) := by
        simp [witnessAt,key,cell,and_assoc]
      constructor
      · rintro (l|⟨u,m⟩)
        · exact ⟨0,Nat.succ_pos _,rfl,.inr ⟨Nat.succ_pos _,l⟩⟩
        obtain ⟨i,p,q⟩ := (ih b).mp m
        exact ⟨_,Nat.succ_lt_succ p,(h i).mpr ⟨u,q⟩⟩
      rintro ⟨_|i,p,q⟩
      · exact .inl (q.2.resolve_left (Nat.succ_ne_zero _ ∘ Eq.symm)).2
      obtain ⟨u,v⟩ := (h i).mp q
      exact .inr ⟨u,(ih b).mpr ⟨_,Nat.lt_of_succ_lt_succ p,v⟩⟩

namespace PR

theorem key_pr : Primrec key :=
  Primrec.list_map Primrec.id (Primrec₂.mk
    ((depth.comp Primrec.snd).pair (addr.comp Primrec.snd)))

theorem witness_pr : PrimrecRel witnessAt := by
  have i := Primrec.fst (α:=ℕ) (β:=Graph × Graph)
  have a := Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=Graph × Graph))
  have b := Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=Graph × Graph))
  have eq := Primrec.eq.comp (key_pr.comp (Primrec.list_take.comp i a))
    (key_pr.comp (Primrec.list_take.comp i b))
  have x := atCell.comp a i
  have y := atCell.comp b i
  have l := Primrec.nat_lt.comp (depth.comp x) (depth.comp y)
  have w := (Primrec.eq.comp (depth.comp x) (depth.comp y)).and
    (Primrec.nat_lt.comp (addr.comp x) (addr.comp y))
  have m := Primrec.list_length.comp a
  exact eq.and ((Primrec.eq.comp i m).or ((Primrec.nat_lt.comp i m).and (l.or w)))

theorem less_pr : PrimrecRel Less := by
  have g := Primrec.list_range.comp (Primrec.list_length.comp
    (Primrec.snd (α:=Graph) (β:=Graph)))
  apply (witness_pr.exists_mem_list.comp g Primrec.id).of_eq
  intro x
  simp only [List.mem_range]
  exact (compare_iff x.1 x.2).symm

theorem below_pr : PrimrecRel Below :=
  (Primrec.eq.comp Primrec.fst Primrec.snd).or (less_pr.comp Primrec.fst Primrec.snd)

end PR

namespace Number
open Encodable
def readScript (n : ℕ) := (decode (α:=Script) n).getD (0,[])
def state (n : ℕ) : Graph := run (readScript n)
def lt (x y : ℕ) := Less (state x) (state y) ∨ state x = state y ∧ x < y

theorem script_pr : Primrec readScript :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

theorem state_pr : Primrec state := PR.run_pr.comp script_pr

theorem lt_pr : PrimrecRel lt := by
  have x := state_pr.comp (Primrec.fst (β:=ℕ))
  have y := state_pr.comp (Primrec.snd (α:=ℕ))
  exact (PR.less_pr.comp x y).or ((Primrec.eq.comp x y).and
    (Primrec.nat_lt.comp Primrec.fst Primrec.snd))

theorem state_mem (x : ℕ) : InTree (state x) := run_tree _

@[simp] theorem state_encode (s : Script) : state (encode s) = run s := by
  unfold state readScript
  rw [Encodable.encodek]
  rfl

theorem state_onto {a : Graph} (h : InTree a) : ∃ i, state i = a := by
  obtain ⟨s,rfl⟩ := run_iff.mp h
  exact ⟨encode s,state_encode s⟩

theorem cofinal (x : ℕ) : ∃ n, Below (state x) (start n) :=
  ⟨_,run_bounded (readScript x)⟩

theorem no_self (x : ℕ) : ¬lt x x :=
  fun e => (Nat.lt_irrefl _) ((e.resolve_left (Less.irrefl _)).2)

theorem trans {x y z : ℕ} (p : lt x y) (q : lt y z) : lt x z := by
  rcases p with l | ⟨e,i⟩ <;> rcases q with m | ⟨f,j⟩
  · exact .inl (l.trans m)
  · exact .inl (f ▸ l)
  · exact .inl (e.symm ▸ m)
  exact .inr ⟨e.trans f,Nat.lt_trans i j⟩

theorem tri (x y : ℕ) : lt x y ∨ x = y ∨ lt y x := by
  rcases earlier_state (state_mem x) (state_mem y) with l | e | l
  · exact .inl (.inl l)
  · rcases Nat.lt_trichotomy x y with m|q|m
    · exact .inl (.inr ⟨e,m⟩)
    · exact .inr (.inl q)
    exact .inr (.inr (.inr ⟨e.symm,m⟩))
  exact .inr (.inr (.inl l))

/-- An embedding of the original domain, with no ordinal equality
assumed between a term and the whole block of its histories. -/
noncomputable def code (a : Term) := (state_onto a.property.tree).choose

@[simp] theorem state_code (a : Term) : state (code a) = a.val :=
  (state_onto a.property.tree).choose_spec

theorem code_lt {a b : Term} : lt (code a) (code b) ↔ prior a b := by
  unfold lt
  rw [state_code,state_code]
  refine or_iff_left ?_
  rintro ⟨e,w⟩
  exact Nat.ne_of_lt w (congrArg code (Subtype.ext e))

#print axioms lt_pr
#print axioms code_lt
end Number
end BLBMS
