import BLBMS.Append

/-! Special copies in the same column. Only internal goal indices
are raised. The outside head is clear and has the same parent and
the same goal in every copy. -/
namespace BLBMS
set_option autoImplicit false

def leap (l d x : Nat) := if x < l then x else x+d

structure Block (a : Graph) (r l : Nat) : Prop where
  graph : Coherent a
  column : IsCol a r
  atRoot : l ∈ heads a r
  final : past a l = a.length
  clear : ¬marked a l

structure Extension (a b : Graph) (r l d : Nat) : Prop extends Block a r l where
  pastes : Paste a b r l r d 0 (leap l d)
  last : past b (l+d) = b.length

structure Repeat (a b : Graph) (r l : Nat) : Prop extends Block a r l where
  current : Coherent b
  initial : Same a b l
  grows : l ≤ b.length
  rootEnd : past b r = b.length
  link : ∀ ⦃x⦄, Previous b r x → ¬marked b x ∧ parent b x = parent a l ∧ dest b x = dest a l

variable {a b : Graph} {r l t d i x y : Nat}

theorem Block.first (h : Block a r l) : Repeat a a r l := by
  have v := (head_within h.atRoot).bound
  refine ⟨h,h.graph,⟨by omega,by omega,fun _ _ => rfl⟩,by omega,
    last_right h.atRoot h.final,?_⟩
  intro x q
  have u := Nat.le_antisymm (head_terminal h.atRoot h.final q.1) (q.2 _ h.atRoot)
  subst x
  exact ⟨h.clear,rfl,rfl⟩

theorem Block.opening (h : Block a r l) : Opening a r l :=
  .whole h.column h.atRoot h.final

theorem bump_depth (l d : Nat) (z : Cell) : (bump l d z).depth = z.depth := by
  unfold bump; split <;> rfl

theorem bump_head (_u : l ≤ x) (h : IsHead a x) {b : Graph}
    (v : cell b (x+d) = bump l d (cell a x))
    (p : height b r = height a r) : Carried a b r r d x (leap l d) := by
  constructor
  · unfold Updated
    rw [v,p,Nat.sub_self,Nat.add_zero,ite_self]
    unfold bump; split <;> rfl
  · rw [dest,dest,v,bump,leap,h.kind]
    simp only [Bool.false_or,decide_eq_true_eq]
    split <;> rfl
  · rw [v]; unfold bump; split <;> rfl

def addBlock (a b : Graph) (l d : Nat) := b ++ (a.drop l).map (bump l d)

theorem addBlock_len (q : l ≤ a.length) (p : b.length = l+d) :
    (addBlock a b l d).length = a.length + d := by simp [addBlock,p]; omega

theorem addBlock_cell (p : b.length = l+d) (m : l ≤ x) (h : x < a.length) :
    cell (addBlock a b l d) (x+d) = bump l d (cell a x) := by
  have u := copy_cell (g := bump l d) p (Nat.le_refl a.length) m h
  rw [part,List.take_of_length_le (by simp)] at u
  exact u

theorem Repeat.transport (h : Repeat a b r l) (p : b.length = l+d) :
    Transport a (addBlock a b l d) r l r d 0 (leap l d) := by
  let c := addBlock a b l d
  have U : Same b c b.length := Same.leftArg _ _
  have V : Same a c l := h.initial.trans (U.down h.grows)
  have R := h.opening.beginLt
  have z := (head_within h.atRoot).bound
  have T := V.eq R
  have e : c.length = a.length+d := addBlock_len (Nat.le_of_lt z) p
  have w : ∀ ⦃x⦄, l ≤ x → x < a.length → (cell c (x+d)).depth = (cell a x).depth := by
    intro i m n
    rw [show cell c (i+d) = _ from addBlock_cell p m n,bump_depth]
  have g : Opening c r (l+d) := by
    have B := h.initial.key.col R h.column
    apply Opening.extend (show Same b c (l+d) from p ▸ U) p B (h.rootEnd.trans p)
    · intro _
      rw [w (Nat.le_refl _) z,← T]
      exact h.opening.first z
    intro i k v
    have m : l ≤ i-d := by omega
    rw [show i = (i-d)+d by omega,w m (by omega),← T]
    exact h.opening.floor m (by omega)
  have J : Mount a c r l r d 0 :=
    ⟨h.opening,g,e,by rw [T,Nat.add_zero],fun _ m k => w m k⟩
  refine ⟨⟨J,V,Nat.le_refl _,?_,?_,?_,?_,?_⟩,.inl rfl,h.graph.toForm⟩
  · intro i l'; simp [leap,show i < l by omega]
  · simp [leap,R]
  · intro i l'; simp [leap,Nat.not_lt.mpr l']
  · intro x v u
    have q := (V.key.mem u).mp v
    rw [leap,if_pos u]
    exact ⟨q,by omega,.stop ⟨g.col,.inr q⟩⟩
  intro i j _ _ v u
  simp [leap,u,show i < l by omega,v]

theorem Repeat.paste (h : Repeat a b r l) (p : b.length = l+d) :
    Paste a (addBlock a b l d) r l r d 0 (leap l d) := by
  let c := addBlock a b l d
  have m := h.transport p
  have k : c.take (l+d) = b := by simp [c,addBlock,←p]
  have v := m.source.beginLt
  have Q : height c r = height a r := congrArg List.length (m.old.key.vis v).symm
  have J := (head_within h.atRoot).bound
  have E : IsHead a l := h.column.head h.atRoot
  have n := Nat.le_refl l
  have w := bump_head n E (addBlock_cell p n J) Q
  have g := h.graph
  have t := (g.link E).pastTarget
  have u := E.parent_lt g.scope
  rw [owner_equal h.atRoot] at t u
  refine ⟨m,g,by rw [k]; exact h.current,?_,?_,?_⟩
  · intro i l' a'
    rw [addBlock_cell p l' a'.bound,bump_depth]
    rw [bump,a'.kind]
    exact g.plain a'
  · intro i l' a'
    exact .inl (bump_head l' a' (addBlock_cell p l' a'.bound) Q)
  intro x A L
  have U : Same b c b.length := Same.leftArg _ _
  have B : x < b.length := by omega
  have y : Previous b r x := by
    refine ⟨(U.key.mem B).mpr L.1,?_⟩
    intro j z
    have b' := (head_within z).bound
    exact Nat.le_of_not_gt fun v => Nat.not_le_of_lt (by omega)
      (L.2.2.2 _ ((U.key.mem b').mp z) v)
  obtain ⟨C,D,F⟩ := h.link y
  exact same_seam h.current.toForm U B ((h.initial.key.col v h.column).head y.1)
    C (by rw [D,m.parent n E w.addr,m.early u]) (by rw [F,w.fixed,m.early t])

theorem Repeat.step (h : Repeat a b r l) (p : b.length = l+d) :
    Repeat a (addBlock a b l d) r l := by
  let c := addBlock a b l d
  have m := h.paste p
  have e := h.column.head h.atRoot
  have k := e.bound
  have A : l+d ∈ heads c r := (m.root_heads (Nat.le_refl _) k).mpr h.atRoot
  have J : past c (l+d) = c.length := by
    rw [m.toMount.past (Nat.le_refl l) k,h.final,m.len]
  have u := m.source.beginLt
  refine ⟨h.toBlock,m.result,m.old,m.old.right,last_right A J,?_⟩
  intro x V
  have L := Nat.le_antisymm (head_terminal A J V.1) (V.2 _ A)
  subst x
  have Q : height c r = height a r := congrArg List.length (m.old.key.vis u).symm
  have w := bump_head (Nat.le_refl l) e (addBlock_cell p (Nat.le_refl l) k) Q
  have t := (h.graph.link e).pastTarget
  have q := e.parent_lt h.graph.scope
  rw [owner_equal h.atRoot] at t q
  rw [m.parent (Nat.le_refl l) e w.addr,m.early q,w.fixed,m.early t]
  exact ⟨by unfold marked; rw [w.star]; exact h.clear,rfl,rfl⟩

end BLBMS
