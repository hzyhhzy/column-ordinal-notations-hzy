import Lexical

/-!
A summand is an ordinary WBM tape with its own implicit empty column 0.
The only empty parent list in a summand is that implicit root. In
particular, ordinary expansion away from a whole-root cut never changes
the colour of a summand, even in the bodies of later copies.
-/
namespace WBMC
open WBM WBM.Control

def Solid (d : Nat) : Tape → Prop
  | [] => True
  | c::t => Solid d t ∧ c.d=d ∧ c.parents≠[] ∧ (t=[] → c::t=triangle d 1)

def Ready (t : Tape) : Prop := Left t ∧ ∃ k, Solid (k+1) t

theorem Solid.snoc {d t} {c : Cell} (h : Solid d t)
    (old : t≠[]) (hcol : c.d=d) (rows : c.parents≠[]) : Solid d (c::t) :=
  ⟨h,hcol,rows,fun e => False.elim (old e)⟩

theorem Solid.grid {d t} (h : Solid d t) {i : Nat} (pos : 0<i) (le : i≤t.length) :
    readGrid d t i≠[] := by
  induction t with
  | nil => simp at le; omega
  | cons c t ih =>
    simp only [readGrid,h.2.1,if_true]
    split
    · exact h.2.2.1
    · simp only [List.length_cons] at le
      exact ih h.1 (by omega)

theorem solid_tri (d n) : Solid d (triangle d n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [triangle,Solid]
    refine ⟨ih,rfl,?_,?_⟩
    · simp [List.replicate_succ]
    · intro e
      have a := congrArg List.length e
      simp only [length_triangle,List.length_nil] at a
      subst n
      rfl

theorem ready_tri (k n) : Ready (triangle (k+1) n) :=
  ⟨tri_left _ _,k,solid_tri _ _⟩

theorem ready_nil : Ready [] := ready_tri 0 0

theorem Ready.tail {c t} (h : Ready (c::t)) : Ready t := by
  obtain ⟨ok,k,h⟩ := h
  exact ⟨ok.1,k,h.1⟩

theorem Ready.one {c} (h : Ready [c]) : ∃ k, [c]=triangle (k+1) 1 := by
  obtain ⟨_,k,h⟩ := h
  exact ⟨k,h.2.2.2 rfl⟩

theorem solid_stage (L : Layout)
    (init : ∀ i, 0<i → i≤L.x → L.grid i≠[])
    (cut : L.p≠0 ∨ L.r≠0) (n i : Nat) (pos : 0<i) (le : i≤L.tip n) :
    L.stage n i ≠ [] := by
  induction n generalizing i with
  | zero => exact init i pos (by simpa [Layout.tip] using le)
  | succ n ih =>
    have geom := L.geometry n
    have grow : L.tip (n+1) = L.tip n + L.span := by
      simp [Layout.tip,Nat.succ_mul,Nat.add_assoc]
    have gap : L.pivot n + L.span = L.tip n := by
      unfold Layout.pivot Layout.tip Layout.span
      have := L.left
      omega
    rw [Layout.stage,addBlock]
    split
    · exact ih i pos (by omega)
    split
    · by_cases r : L.r=0
      · have p : L.p≠0 := cut.resolve_right (fun ne => ne r)
        simpa [r] using ih (L.pivot n) (by unfold Layout.pivot; omega) (Nat.le_of_lt geom.1)
      · have hl : L.r < (L.stage n (L.tip n)).length :=
          (List.getElem?_eq_some_iff.mp (L.edge_tip n)).1
        intro e
        have := congrArg List.length e
        simp only [List.length_append,List.length_take,List.length_nil] at this
        omega
    · have h := ih (L.pivot n+(i-L.tip n)) (by omega) (by omega)
      simpa using h

theorem positive_cut (P : Plan) (cut : P.a.parents≠[0]) :
    P.L.p≠0 ∨ P.L.r≠0 := by
  change P.root≠0 ∨ P.row≠0
  by_cases h : P.root=0
  · refine .inr (fun e => cut ?_)
    have q : P.a.parents.take P.row ++ [P.root] = P.a.parents :=
      List.take_append_getLast _ _
    simpa [e,h] using q.symm
  · exact .inl h

theorem solid_copy (P : Plan) (h : Solid P.a.d (P.a::P.t))
    (cut : P.a.parents≠[0]) {s} (o : P.offset s<P.L.span) :
    P.copyList s≠[] := by
  have init : ∀ i, 0<i → i≤P.L.x → P.L.grid i≠[] :=
    fun _ p le => h.grid p le
  have pos : 0 < P.column s := by
    have a : 0<P.L.x := by change 0<P.t.length+1; omega
    unfold Plan.column Layout.tip
    omega
  have le : P.column s ≤ P.L.tip (P.block s+1) := by
    unfold Plan.column Layout.tip
    rw [Nat.succ_mul]; omega
  have e := solid_stage P.L init (positive_cut P cut) _ _ pos le
  simpa [Plan.copyList] using e

theorem solid_back (P : Plan) (h : Solid P.a.d P.t)
    {v} (e : Selected P.a P.t v) (z : Cursor) :
    (P.backCell z v).d=P.a.d ∧ (P.backCell z v).parents≠[] := by
  have pos : 0<v.t := by
    apply Nat.pos_of_ne_zero
    intro zero
    have same := e.same
    have := P.pos
    simp only [Key.base,zero,col_zero,altitude] at same
    omega
  exact ⟨e.same,h.grid pos (Nat.le_of_lt_succ e.left)⟩

theorem solid_build (P : Plan) (h : Solid P.a.d (P.a::P.t)) (tail : P.t≠[])
    (cut : P.a.parents≠[0]) (s) : Solid P.a.d (P.build s).w := by
  induction s with
  | zero => exact h.1
  | succ s ih =>
    have nonempty : (P.build s).w≠[] := by
      have l := List.length_pos_iff.mpr tail
      exact List.length_pos_iff.mp (by rw [P.len]; omega)
    rw [Plan.build,Plan.write]
    split
    · rename_i ordinary
      have c := solid_copy P h cut ordinary
      rw [Plan.ordinary]
      split
      · exact ih.snoc nonempty rfl c
      · exact ih.snoc nonempty rfl c
    · rename_i off
      have e : Selected P.a P.t (P.items.get ⟨_,P.index off⟩) :=
        directory_ok (List.get_mem ..)
      obtain ⟨same,rows⟩ := solid_back P h.1 e (P.build s)
      exact ih.snoc nonempty same rows

theorem internal_plan {c : Cell} {t} (r : Ready (c::t)) :
    0<c.d ∧ c.parents≠[] ∧ Solid c.d (c::t) := by
  obtain ⟨_,k,h⟩ := r
  exact ⟨by rw [h.2.1]; omega,h.2.2.1,h.2.1.symm ▸ h⟩

theorem ready_internal {c : Cell} {t} (r : Ready (c::t))
    (tail : t≠[]) (cut : c.parents≠[0]) (n) : Ready (calculate (c::t) n) := by
  obtain ⟨pos,rows,h⟩ := internal_plan r
  let P : Plan := ⟨c,t,pos,r.1,rows⟩
  refine ⟨(single _ _ r.1 n).left,c.d-1,?_⟩
  rw [Nat.sub_add_cancel pos,onPlan P n]
  exact solid_build P h tail cut _

end WBMC
