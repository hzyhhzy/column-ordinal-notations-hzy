import Projection

namespace WBM
open WBM.Control
noncomputable section

def rootPlan (d : Nat) : Plan :=
  ⟨baseCell (d+1) 0,[],Nat.zero_lt_succ _,tri_left (d+1) 1,by simp [baseCell]⟩

@[simp] theorem root_items (d) : (rootPlan d).items=[] := directory_nil _ (by decide : 1<2)
@[simp] theorem root_span (d) : (rootPlan d).L.span=1 := rfl
@[simp] theorem root_width (d) : (rootPlan d).width=1 := by simp [Plan.width]
@[simp] theorem root_block (d s) : (rootPlan d).block s=s := by simp [Plan.block]
@[simp] theorem root_offset (d s) : (rootPlan d).offset s=0 := by simp [Plan.offset]; omega
@[simp] theorem root_tip (d j) : (rootPlan d).L.tip j=1+j := by
  simp [Layout.tip]; rfl
@[simp] theorem root_pivot (d j) : (rootPlan d).L.pivot j=j := by
  have : (rootPlan d).L.p=0 := rfl
  simp [Layout.pivot,this]
@[simp] theorem root_addr (d) : (rootPlan d).addr=1 := rfl
@[simp] theorem root_row (d) : (rootPlan d).L.r=0 := rfl

theorem root_grid (d s) : (rootPlan d).L.stage s s=[] := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Layout.stage,addBlock]
    simp [show 1+s=s+1 by omega,ih]

@[simp] theorem root_parents (d s) : (rootPlan d).copyList s=[] := by
  rw [((rootPlan d).quiet (s:=s) (by decide : 1<2)).2.2.2,root_addr,root_block,Nat.add_comm]
  exact root_grid d (1+s)

theorem root_step (d s) (z : Cursor) :
    (rootPlan d).write s z = if d=0 then z.put blank else
      z.remember 0 ((rootPlan d).downCell s z) := by
  have q : (rootPlan d).a.q=1 := rfl
  have col : (rootPlan d).a.d=d+1 := rfl
  simp [Plan.write,Plan.ordinary,Plan.front,q,col]

theorem tri_on (d n i) : On (history (triangle d n)) i ↔ 0<i ∧ i≤n := by
  induction n with
  | zero =>
    constructor
    · intro v; cases v
    · omega
  | succ n ih =>
    let c := (baseCell d n).control
    let t := history (triangle d n)
    have len : t.length=n := by simp [t]
    have e : atCol t c.b = t := by
      change atCol t n=t
      simp [atCol,len]
    change On (c::t) i ↔ _
    constructor
    · intro h
      cases h with
      | last => omega
      | prior old =>
        rw [e] at old
        have := ih.mp old; omega
    · intro h
      by_cases eq : i=n+1
      · rw [eq,←len]
        exact .last
      · apply On.prior
        rw [e]
        exact ih.mpr (by omega)

theorem diagonal_eq (d n) : markerTable d (history (triangle d n)) = edgeId d n := by
  funext k i j
  apply propext
  simp only [markerTable,edgeId,tri_on]
  constructor <;> intro h <;> refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

theorem down_is_base {d s} {z : Cursor} (e : z.w=triangle (d+1) s)
    (old : z.low 0=s) : (rootPlan (d+1)).downCell s z = baseCell (d+1) s := by
  have col : (rootPlan (d+1)).a.d-1=d+1 := rfl
  have eq : atCol (history (triangle (d+1) s)) s=history (triangle (d+1) s) :=
    by simp [atCol]
  simp only [Plan.downCell,root_offset,root_block,old,Cursor.mark,col,e,eq,diagonal_eq]
  rfl

theorem builds_triangle (d n) :
    ((rootPlan (d+1)).build n).w=triangle (d+1) n ∧
    ((rootPlan (d+1)).build n).low 0=n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ s ih =>
    rw [Plan.build,root_step,if_neg (Nat.succ_ne_zero _), down_is_base ih.1 ih.2]
    simp only [Cursor.remember, if_true, ih.1,length_triangle]
    exact ⟨rfl,trivial⟩

theorem outputs_triangle (d n) : (rootPlan (d+1)).output n=triangle (d+1) n := by
  rw [Plan.output,root_width,Nat.mul_one]
  exact (builds_triangle d n).1

theorem outputs_flat (n) : (rootPlan 0).output n=flats n := by
  rw [Plan.output,root_width,Nat.mul_one]
  induction n with
  | zero => rfl
  | succ n h =>
    rw [Plan.build,root_step,if_pos rfl]
    simp only [Cursor.put,h,flats,List.replicate_succ]

end
end WBM
