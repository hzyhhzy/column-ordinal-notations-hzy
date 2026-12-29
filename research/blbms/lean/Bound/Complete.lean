import Bound.Raw

namespace BLBMS.PR

theorem shift : Primrec₂ Fill.shift := by
  apply Primrec₂.mk
  have f := Primrec.fst (α:=Fill) (β:=ℕ)
  have x := Primrec.snd (α:=Fill) (β:=ℕ)
  have r := f_r.comp f
  have d := f_d.comp f
  have u := match_pr (f_a.comp f) r (f_t.comp f) (f_i.comp f) x
  exact Primrec.ite (Primrec.nat_lt.comp x r) x
    (Primrec.ite (Primrec.eq.comp (Primrec.beq.comp x r) (Primrec.const true))
      (f_t.comp f) (Primrec.ite (Primrec.nat_le.comp d x)
        (Primrec.nat_add.comp (f_i.comp f) (Primrec.nat_sub.comp x d)) u))

theorem move : Primrec₂ Fill.move := by
  apply Primrec₂.mk
  have f := Primrec.fst (α:=Fill) (β:=Cell)
  have z := atCell.comp (f_a.comp f) (f_i.comp f)
  have m := Primrec.list_length.comp (visible_pr.comp (f_a.comp f) (f_t.comp f))
  have b := depth.comp (atCell.comp (f_a.comp f) (f_d.comp f))
  have v : Primrec₂ (fun p : Fill × Cell => p.1.shift) :=
    Primrec₂.mk (shift.comp (f.comp Primrec.fst) Primrec.snd)
  exact carry_pr (addr.comp z) (Primrec.nat_sub.comp m (addr.comp z))
    (Primrec.nat_sub.comp (depth.comp z) b) (Primrec.const 1) v Primrec.snd

theorem fresh : Primrec Fill.fresh :=
  mk (depth.comp (atCell.comp f_a f_i)) (addr.comp (atCell.comp f_a f_i))
    (Primrec.const true) f_d

theorem block : Primrec Fill.block :=
  Primrec.list_cons.comp fresh (Primrec.list_map
    (part_pr f_a (Primrec.succ.comp f_d) (past_pr.comp f_a f_d)) move)

theorem place : Primrec₂ Fill.place := by
  apply Primrec₂.mk
  have f := Primrec.fst (α:=Fill) (β:=Graph)
  have i := f_i.comp f
  have w := (Primrec.nat_sub.comp (past_pr.comp f_a f_d) f_d).comp f
  have u : Primrec₂ (fun p : Fill × Graph => bump p.1.i p.1.width) :=
    Primrec₂.mk (bump_pr (i.comp Primrec.fst) (w.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_append.comp (Primrec.list_take.comp i Primrec.snd)
    (Primrec.list_append.comp (block.comp f)
      (Primrec.list_map (Primrec.list_drop.comp i Primrec.snd) u))

theorem allowed : Primrec Fill.allowed := by
  have g := goal.comp (atCell.comp f_a f_i)
  have u := Primrec.not.comp (Primrec.beq.comp f_d f_r)
  have v := Primrec.or.comp (Primrec.beq.comp g f_r) (Primrec.nat_lt.comp f_d g).decide
  exact Primrec.and.comp (Primrec.and.comp u v)
    (Primrec.nat_le.comp (past_pr.comp f_a f_d) f_t).decide

theorem disagree : Primrec₂ disagrees := by
  apply Primrec₂.mk
  have i := Primrec.snd (α:=Graph) (β:=ℕ)
  have b := Primrec.list_take.comp (Primrec.succ.comp i) Primrec.fst
  have z := atCell.comp b i
  have g := scan_pr.comp (forScan_pr.comp (Primrec.list_take.comp i b) z) i
  exact Primrec.and.comp (Primrec.not.comp (column.comp z))
    (Primrec.not.comp (Primrec.beq.comp g (goal.comp z)))

theorem mismatch_pr : Primrec mismatch :=
  find (Primrec.list_range.comp Primrec.list_length) disagree

theorem request_pr : Primrec₂ request := by
  apply Primrec₂.mk
  have i := Primrec.snd (α:=Graph) (β:=ℕ)
  have b := Primrec.list_take.comp (Primrec.succ.comp i) Primrec.fst
  have z := atCell.comp b i
  have g := scan_pr.comp (forScan_pr.comp (Primrec.list_take.comp i b) z) i
  exact fBuild.comp (b.pair (i.pair ((owner_pr.comp b i).pair ((parent_pr.comp b i).pair g))))

/-- Both completion and rejection are fixed points of this iteration.
The output projection distinguishes them. -/
def iterateFill (a : Graph) : Graph :=
  match check a with
  | .insert b => b
  | _ => a

def result (a : Graph) : Option Graph :=
  if mismatch a = none then some a else none

theorem complete_by_iteration (n : ℕ) (a : Graph) :
    complete n a = result (iterateFill^[n] a) := by
  induction n generalizing a with
  | zero =>
    change complete 0 a = result a
    rw [complete,result]
    by_cases h : mismatch a = none
    · rw [if_pos (no_mismatch.mpr h),if_pos h]
    rw [if_neg (mt no_mismatch.mp h),if_neg h]
  | succ n ih =>
    rw [Function.iterate_succ_apply,← ih]
    cases e : check a with
    | done =>
      have : complete n a = some a := by cases n <;> simp [complete,e]
      simp [iterateFill,e,complete,this]
    | insert b => simp [complete,iterateFill,e]
    | reject =>
      have : complete n a = none := by cases n <;> simp [complete,e]
      simp [iterateFill,e,complete,this]

theorem iterate_pr : Primrec iterateFill := by
  have r := request_pr.comp Primrec.fst Primrec.snd
  let applyAt := fun (a : Graph) (i : ℕ) =>
    if (request a i).allowed then (request a i).place a else a
  have u : Primrec₂ applyAt := Primrec₂.mk (Primrec.ite
    (Primrec.eq.comp (allowed.comp r) (Primrec.const true))
    (place.comp r Primrec.fst) Primrec.fst)
  apply (Primrec.option_casesOn mismatch_pr Primrec.id u).of_eq
  intro a
  unfold iterateFill check
  cases mismatch a with
  | none => rfl
  | some i => cases e : (request a i).allowed <;> simp [applyAt,e]

theorem result_pr : Primrec result :=
  Primrec.ite (Primrec.eq.comp mismatch_pr (Primrec.const none)) Primrec.option_some
    (Primrec.const none)

theorem complete_pr : Primrec₂ complete := by
  apply Primrec₂.mk
  have h : Primrec₂ (fun (_ : ℕ × Graph) => iterateFill) :=
    Primrec₂.mk (iterate_pr.comp Primrec.snd)
  exact (result_pr.comp (Primrec.nat_iterate Primrec.fst Primrec.snd h)).of_eq
    fun _ => (complete_by_iteration _ _).symm

theorem eval_pr {A : Type} [Primcodable A] {k n : A → ℕ} {a : A → Graph}
    (u : Primrec k) (v : Primrec a) (w : Primrec n) :
    Primrec fun x => evalFS (k x) (a x) (n x) := by
  have t : Primrec₂ (fun (_ : A) => canon) := Primrec₂.mk (canon_pr.comp Primrec.snd)
  exact Primrec.option_map (complete_pr.comp u (raw_pr.comp (normalize_pr.comp v) w)) t

theorem perform_pr : Primrec₂ perform := by
  apply Primrec₂.mk
  have a := Primrec.fst (α:=Graph) (β:=Instruction)
  have k := Primrec.fst.comp (Primrec.snd (α:=Graph) (β:=Instruction))
  have f := Primrec.snd.comp (Primrec.snd (α:=Graph) (β:=Instruction))
  have n := Primrec.nat_sub.comp k (Primrec.const 1)
  have e := Primrec.or.comp (isEmpty.comp a)
    (Primrec.not.comp (readable_pr.comp (normalize_pr.comp a) n))
  exact Primrec.ite (Primrec.eq.comp k (Primrec.const 0))
    (Primrec.ite (Primrec.nat_lt.comp f (Primrec.list_length.comp a))
      (Primrec.option_some.comp (cut_pr.comp f a)) (Primrec.const none))
    (Primrec.ite (Primrec.eq.comp e (Primrec.const true)) (Primrec.const none) (eval_pr f a n))

theorem advance_pr : Primrec₂ advance :=
  Primrec₂.mk (Primrec.option_getD.comp (perform_pr.comp Primrec.fst Primrec.snd) Primrec.fst)

theorem run_pr : Primrec run := fold Primrec.snd (start_pr.comp Primrec.fst) advance_pr

#print axioms run_pr
end BLBMS.PR
