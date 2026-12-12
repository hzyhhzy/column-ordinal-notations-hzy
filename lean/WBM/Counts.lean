import Exact

/-! Integer weights of suffixes of parent lists. No traversal down
    an ordinal is needed to calculate any digit. -/
namespace WBM

abbrev Scores := Nat → Nat → Nat

def weigh (f : Scores) : Nat → List Nat → Nat
  | _, [] => 1
  | r, p::ps => f p r + weigh f (r+1) ps

def scores (d : Nat) : Tape → Scores
  | [] => fun _ _ => 1
  | c::t => fun i r =>
    if i=t.length+1 then
      if c.d=d then weigh (scores d t) r (c.parents.drop r) else 1
    else scores d t i r

def digit (t : Tape) (x : Cell) := x.d-1+weigh (scores x.d t) 0 x.parents

def digits : Tape → List Nat
  | [] => [1]
  | c::t => digits t ++ [digit t c]

theorem weigh_congr {f g : Scores} {l : List Nat} (r)
    (h : ∀ i ∈ l, ∀ j, f i j=g i j) : weigh f r l=weigh g r l := by
  induction l generalizing r with
  | nil => rfl
  | cons p ps ih =>
    rw [weigh,weigh,h p (by simp),ih _ (fun i hi => h _ (by simp [hi]))]

theorem weigh_join (f : Scores) (r : Nat) (l m : List Nat) :
    weigh f r (l++m) + 1 = weigh f r l + weigh f (r+l.length) m := by
  induction l generalizing r with
  | nil => simp [weigh,Nat.add_comm]
  | cons p ps ih =>
    simp only [List.cons_append,List.length_cons,weigh]
    have v := ih (r+1)
    rw [show r+(ps.length+1)=r+1+ps.length by omega]
    omega

@[simp] theorem score_zero (d t r) : scores d t 0 r=1 := by
  induction t with
  | nil => rfl
  | cons x t ih => simp [scores,ih]

theorem Left.score {t} (h : Left t) (d i r) :
    scores d t i r=weigh (scores d t) r ((readGrid d t i).drop r) := by
  induction t with
  | nil => simp [readGrid,weigh,scores]
  | cons c t ih =>
    have old : ∀ j≤t.length, ∀ k, scores d (c::t) j k = scores d t j k := by
      intro j hj k
      simp [scores,show j≠t.length+1 by omega]
    have info : ∀ j ∈ readGrid d (c::t) i, j≤t.length := by
      intro j hmem
      obtain ⟨k,hj⟩ := List.mem_iff_getElem?.mp hmem
      have e : edges (readGrid d (c::t)) i k j := hj
      rw [readGrid_edges] at e
      by_cases eq : i=t.length+1
      · rw [wires] at e
        simp only [eq,if_true] at e
        exact h.2 _ (List.mem_of_getElem? e.2)
      · simp only [wires,if_neg eq] at e
        suffices ∀ v : Tape, Left v → (∀ a b u, wires d v a b u → u≤v.length) from
          this _ h.1 i k j e
        intro v
        induction v with
        | nil => exact fun _ _ _ _ impossible => False.elim impossible
        | cons x v ih =>
          intro ok a b u e
          simp only [wires] at e
          split at e
          · exact Nat.le_succ_of_le (ok.2 u (List.mem_of_getElem? e.2))
          · exact Nat.le_succ_of_le (ih ok.1 _ _ _ e)
    rw [weigh_congr (g:=scores d t) r
      (fun j m => old j (info j (List.mem_of_mem_drop m)))]
    by_cases e : i=t.length+1
    · by_cases same : c.d=d <;> simp [readGrid,scores,e,same,weigh]
    · simp [scores,readGrid,e,ih h.1]

theorem Left.score_at {t : Tape} {x : Cell} (h : Left (x::t)) (d i r) (old : i<t.length+1) :
    scores d t i r=weigh (scores d t) r ((readGrid d (x::t) i).drop r) := by
  rw [grid_old old]
  exact Left.score h.1 d i r

namespace Plan
open Columns
variable (P : Plan)

theorem first_list :
    P.copyList 0 = P.a.parents.take P.row ++ (P.grid P.root).drop P.row := by
  have base : P.column 0=P.addr := by simp [column,Layout.tip,offset,block]; rfl
  have t : P.L.stage (P.block 0+1) (P.column 0) =
      (P.grid P.addr).take P.row ++ (P.grid P.root).drop P.row := by
    rw [base,show P.block 0=0 by simp [block],Layout.stage,addBlock,
      if_neg (by simp [Layout.tip,L]),
      if_pos (by simp [Layout.tip]; rfl)]
    simp [Layout.stage,Layout.tip,Layout.pivot,L]
  have id : P.copyList 0=P.L.stage (P.block 0+1) (P.column 0) := by
    unfold copyList
    apply Eq.trans _ (List.map_id _)
    apply List.map_congr_left
    intro i hi
    have h := (P.L.left_grid P.ok_grid _).atRow hi
    rw [base] at h
    simp [widen,Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  rw [id,t,show P.grid P.addr=P.a.parents by simp [grid,readGrid,addr]]

theorem first_weight :
    weigh (scores P.a.d P.t) 0 (P.copyList 0) + 1 =
      weigh (scores P.a.d P.t) 0 P.a.parents := by
  let f := scores P.a.d P.t
  let l := P.a.parents.take P.row
  let m := (P.grid P.root).drop P.row
  have len : 0+l.length=P.row := by
    simp [l,row]
  have eq : l++[P.root]=P.a.parents := List.take_append_getLast _ _
  have a := weigh_join f 0 l m
  have b := weigh_join f 0 l [P.root]
  rw [len] at a
  rw [len,eq,weigh,weigh] at b
  have ht : f P.root P.row=weigh f P.row m := Left.score_at P.ok _ _ _ P.earlier
  rw [first_list]
  change weigh f 0 (l++m) + 1=weigh f 0 P.a.parents
  omega

end Plan
end WBM
