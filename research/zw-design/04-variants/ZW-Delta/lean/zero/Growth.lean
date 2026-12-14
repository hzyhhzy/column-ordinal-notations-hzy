import Regular
namespace ZWr

structure Keeps (A B : Tbl) : Prop where
  len : A.length ≤ B.length
  prior : ∀ i, i < A.length → B.row i=A.row i

variable {A B C : Tbl}
theorem Keeps.cat (A B : Tbl) : Keeps A (A++B) := by
  exact ⟨by simp,fun _ h => tbl_left h⟩

theorem Keeps.refl (A : Tbl) : Keeps A A := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem Keeps.trans (s : Keeps A B) (t : Keeps B C) : Keeps A C :=
  ⟨Nat.le_trans s.len t.len,fun i it =>
    (t.prior i (Nat.lt_of_lt_of_le it s.len)).trans (s.prior i it)⟩

theorem Keeps.map (s : Keeps A B) : Respect A B id where
  bound i it := Nat.lt_of_lt_of_le it s.len
  inj i _ j _ eq := eq
  src i it := by rw [id_eq,s.prior i it]
  cut i it := by rw [id_eq,s.prior i it]
  square i it k _ _ := by rw [id_eq,s.prior i it,id_eq]

theorem Keeps.native (s : Keeps A B) {i} (m : Native A i) : Native B i :=
  ⟨Nat.lt_of_lt_of_le m.1 s.len,by rw [s.prior _ m.1,m.2]⟩

theorem Keeps.grade (s : Keeps A B) {i} (it : i<A.length) : B.grade i=A.grade i :=
  congrArg Wire.g (s.prior i it)

variable {D N h i : Nat} {e : Wire} {X : Col}

theorem Local.extend {d} (r : Local D N h A i e) (lt : i<A.length)
    (s : Keeps A B) (le : d≤h) : Local D N d B i e := by
  refine ⟨r.size,r.pos,r.max,r.map.comp s.map,r.old,?_,r.marked,r.last⟩
  intro same
  obtain ⟨id',p,a,t⟩ := r.birth same
  exact ⟨id',fun k ki => (p _ ki).trans (s.prior k (by omega)).symm,
    Nat.le_trans le a,t⟩

theorem lower (L : Legal D N X) (d : Nat) (sm : d≤X.h) :
    Legal D N (.mk d X.tab) := by
  refine .intro (Nat.le_trans sm L.limit) ?_ ?_
  · exact fun _ it => (L.shape _ it).extend it (.refl _) sm
  · exact fun _ it => L.prev it

def FitsCut (X : Col) (p : Option Nat) :=
  ∀ i, p=some i → Native X.tab i ∧ (X.tab.grade i=2 → X.h=2 ∧ X.tab.length=i+1)

def add (X : Col) (p : Option Nat) := Col.mk X.h (X.tab++[birth X p])

theorem legal_add {p} (L : Legal D N X) (pos : 2≤X.h) (top : X.h=D → X.tab.length<N)
    (fit : FitsCut X p) : Legal D N (add X p) := by
  let t := birth X p
  have s : Keeps X.tab (add X p).tab := Keeps.cat _ _
  refine .intro L.limit ?_ ?_
  · intro j hj
    change j<(X.tab++[t]).length at hj
    simp only [List.length_append,List.length_cons,List.length_nil] at hj
    by_cases lt : j<X.tab.length
    · rw [s.prior _ lt]
      exact (L.shape _ lt).extend lt s (Nat.le_refl _)
    have eq : j=X.tab.length := by omega
    subst j
    simp only [add,Col.tab_mk,Col.h_mk,tbl_add]
    exact ⟨Nat.le_refl _,pos,L.limit,s.map,fun _ it => it,fun _ =>
      ⟨rfl,fun _ lt => (s.prior _ lt).symm,Nat.le_refl _,top⟩,
      fun i hi => (fit i hi).1, fun i hi => (fit i hi).2⟩
  · intro j hj
    by_cases lt : j<X.tab.length
    · rw [s.prior _ lt]
      exact L.prev lt
    simp [add] at hj
    have eq : j=X.tab.length := by omega
    subst j
    simpa only [add,Col.tab_mk,tbl_add,birth_src] using L

theorem branch_more (X : Col) (j) :
    branch X (j+1)=add (branch X j) (tip X j) := by
  simp [branch,add]

theorem branch_keeps (X j) : Keeps X.tab (branch X j).tab := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [branch_more]
    exact ih.trans (.cat _ _)

theorem hit_mark {j k : Nat} (hit : (marks A)[j]?=some k) : Native A k := by
  have h := List.mem_filter.mp (List.mem_of_getElem? hit)
  exact ⟨List.mem_range.mp h.1,eq_of_beq h.2⟩

theorem branch_end {X : Col} {j} :
    (branch X (j+1)).tab.row (X.tab.length+j) = birth (branch X j) (tip X j) := by
  rw [branch_more,add,Col.tab_mk,←branch_len X j,tbl_add]

theorem branch_grows (X : Col) (j : Nat) :
    Keeps (branch X 1).tab (branch X (j+1)).tab := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    rw [branch_more X (j+1)]
    exact ih.trans (.cat _ _)

theorem cut_ok (high : 2<X.h) (L : Legal D N X) (j) :
    FitsCut (branch X j) (tip X j) := by
  intro i hp
  cases j with
  | zero => simp [tip] at hp
  | succ j =>
    by_cases special : X.tab.length=0 ∧ 3<X.h
    · simp [tip,special] at hp
      subst i
      have n : Native (branch X 1).tab 0 := by
        have e := branch_end (X:=X) (j:=0)
        rw [special.1] at e
        refine ⟨by simp,?_⟩
        rw [show (branch X 1).tab.row 0 = birth (branch X 0) (tip X 0) from e]
        simp [special.1]
      have s := branch_grows X j
      refine ⟨s.native n,?_⟩
      rw [s.grade n.1]
      have lev : (branch X 1).tab.grade 0=X.h-1 := by
        have e := branch_end (X:=X) (j:=0)
        rw [special.1] at e
        unfold Tbl.grade
        rw [show (branch X 1).tab.row 0 = birth (branch X 0) (tip X 0) from e]
        simp
      omega
    simp only [tip,if_neg special] at hp
    cases e : (marks X.tab)[j]? with
    | some k =>
      simp [pointer,e] at hp
      subst k
      have nat := hit_mark e
      have big := (L.shape.native nat).2.2.1
      refine ⟨(branch_keeps X _).native nat,?_⟩
      rw [(branch_keeps X _).grade nat.1]
      omega
    | none =>
      simp [pointer,e] at hp
      subst i
      constructor
      · exact ⟨by simp,by rw [branch_end,birth_base,branch_len]⟩
      · simp only [Tbl.grade,branch_end,birth_g,branch_h,branch_len]
        omega

theorem legal_branch (L : Legal D N X) (high : 2<X.h) (j : Nat) :
    Legal D N (branch X j) := by
  induction j with
  | zero => exact lower L _ (Nat.sub_le _ _)
  | succ j ih =>
    rw [branch_more]
    have lim := L.limit
    exact legal_add ih (by simp;omega) (by simp; omega) (cut_ok high L j)

end ZWr
