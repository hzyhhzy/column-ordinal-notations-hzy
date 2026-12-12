import Invariant

namespace WBM
open WBM.Control Columns
noncomputable section

theorem matrix_bound {d} (t : Tape) :
    (matrix d t).width ≤ t.length+1 ∧
    ∀ i r u, i<(matrix d t).width → (matrix d t).edges i r u → wires d t i r u := by
  induction t with
  | nil => simp [matrix,wires]
  | cons c t ih =>
    rw [matrix]
    split
    · exact ⟨by simp,fun _ _ _ _ e => e⟩
    · refine ⟨by simp;omega,?_⟩
      intro i r u hi e
      simp only [wires,if_neg (show i ≠ t.length+1 by omega)]
      exact ih.2 _ _ _ hi e

theorem grid_old {d t i} {c : Cell} (h : i<t.length+1) :
    readGrid d (c::t) i = readGrid d t i := by
  simp [readGrid,Nat.ne_of_lt h]

namespace Plan
variable (P : Plan)

theorem newest (s) (low : P.a.q<2) :
    readGrid P.a.d (P.build (s+1)).w (P.addr+s) = P.copyList s := by
  rw [build,write,dif_pos (P.quiet (s:=s) low).1,ordinary]
  have e : P.addr+s=(P.build s).w.length+1 := by rw [len,addr]; omega
  rw [e]
  split
  · simp [Cursor.advance,readGrid,seam,Cell.d,cut]
  · split
    · rename_i no empty
      split
      · rename_i one
        simp [Cursor.put,blank,readGrid,empty,one]
      · have ne : (P.downCell s (P.build s)).d≠P.a.d :=
          Nat.ne_of_lt (Nat.sub_lt P.pos (Nat.zero_lt_succ 0))
        simp [Cursor.remember,readGrid,ne,empty]
    · have eq : (P.nextCell s (P.build s)).d=P.a.d := rfl
      simp only [Cursor.advance,readGrid,if_pos eq]
      rfl

theorem right_edge (s) (low : P.a.q<2) : P.addr+s<P.L.tip (P.block s+1) := by
  have eq := (P.quiet (s:=s) low).2.1
  change P.addr+s<P.addr+(P.block s+1)*P.L.span
  have h := Nat.mod_lt s P.width_pos
  have v := Nat.mod_add_div s P.width
  rw [Nat.mul_comm P.width] at v
  rw [Nat.succ_mul,←eq]
  unfold block
  omega

theorem projection {n s} (low : P.a.q<2) (bound : s≤n*P.width) :
    ∀ i, i<P.addr+s → readGrid P.a.d (P.build s).w i=P.L.stage n i := by
  induction s with
  | zero =>
    intro i hi
    change i<P.t.length+1 at hi
    have e : i<P.L.tip 0 := by simpa [Layout.tip] using (show i<P.L.x from hi)
    rw [P.L.keep (Nat.zero_le n) e]
    exact (grid_old (c:=P.a) hi).symm
  | succ s ih =>
    intro i h
    by_cases small : i<P.addr+s
    · rw [build]
      obtain ⟨c,eq⟩ := P.one_more s (P.build s)
      rw [eq,grid_old (by rw [len]; unfold addr at small; omega)]
      exact ih (by omega) i small
    have last : i=P.addr+s := by omega
    subst i
    have le : P.block s + 1 ≤ n := (Nat.div_lt_iff_lt_mul P.width_pos).mpr bound
    rw [P.newest s low,(P.quiet low).2.2.2]
    exact (P.L.keep le (P.right_edge s low)).symm

theorem copy (n) (low : P.a.q<2) :
    MatrixCopy n (matrix P.a.d (P.output n)) (matrix P.a.d (P.a::P.t)) := by
  have full := P.L.full n
  have eq : matrix P.a.d (P.a::P.t)=⟨P.L.x+1, edges P.L.grid⟩ := by
    change matrix P.a.d (P.a::P.t) = ⟨P.t.length+1+1,edges (readGrid P.a.d (P.a::P.t))⟩
    rw [matrix,if_pos rfl,readGrid_edges]
  rw [eq]
  refine ⟨P.L.x,P.L.p,P.L.r,rfl,P.L.left,P.L.edge,?_⟩
  simp only
  rw [full]
  have size : (matrix P.a.d (P.output n)).width≤P.addr+n*P.width := by
    have h := (matrix_bound (d:=P.a.d) (P.output n)).1
    rw [output,len] at h
    unfold addr output; omega
  refine ⟨?_,?_⟩
  · rw [(P.quiet (s:=0) low).2.1] at size
    exact size
  · intro i k u bound edge
    have prior := (matrix_bound _).2 _ _ _ bound edge
    rw [←readGrid_edges] at prior
    unfold edges at prior
    rw [output,P.projection low (Nat.le_refl _) i (Nat.lt_of_lt_of_le bound size)] at prior
    exact prior

theorem allowed (n) : Move (P.output n) (P.a::P.t) := by
  cases n with
  | zero =>
    rw [output,Nat.zero_mul,build]
    exact .delete P.ok.1
  | succ n =>
    have h := P.invariant ((n+1)*P.width)
    by_cases high : 2≤P.a.q
    · exact .active P.pos high (h.active high (Nat.mul_pos (Nat.zero_lt_succ _) P.width_pos)) h.left
    · have low := Nat.lt_of_not_ge high
      exact .quiet P.pos low (h.idle low) h.left (P.copy _ low)

end Plan
end
end WBM
