import Bound.Scope

namespace BLBMS.PR
variable {A : Type} [Primcodable A]

def stuck (a : Graph) (r i : ℕ) :=
  (cell a i).column || owner a i == r || !(cell a i).star

def follow (a : Graph) (r i : ℕ) :=
  if stuck a r i then i else (cell a i).goal

def arrived (a : Graph) (r i : ℕ) :=
  !(cell a i).column && owner a i == r

theorem allStar_walk (a : Graph) (r k i : ℕ) :
    allStar a r (k+1) i = arrived a r ((follow a r)^[k] i) := by
  induction k generalizing i with
  | zero => simp [allStar,arrived]
  | succ k ih =>
    have h : allStar a r (k+2) i = allStar a r (k+1) (follow a r i) := by
      cases e : (cell a i).column <;> cases v : (cell a i).star <;>
        by_cases j : owner a i = r <;>
        simp [follow,stuck,e,v,j,allStar]
    rw [Function.iterate_succ_apply,h,ih]

theorem walk {a : A → Graph} {r k i : A → ℕ}
    (u : Primrec a) (v : Primrec r) (w : Primrec k) (q : Primrec i) :
    Primrec (fun x => allStar (a x) (r x) (k x) (i x)) := by
  have z := atCell.comp (u.comp (Primrec.fst (β:=ℕ))) Primrec.snd
  have c := Primrec.beq.comp
    (owner_pr.comp (u.comp (Primrec.fst (β:=ℕ))) Primrec.snd)
    (v.comp Primrec.fst)
  have b := Primrec.or.comp (Primrec.or.comp (column.comp z) c) (Primrec.not.comp (star.comp z))
  have p : Primrec₂ (fun x => follow (a x) (r x)) :=
    Primrec₂.mk (Primrec.ite (Primrec.eq.comp b (Primrec.const true)) Primrec.snd (goal.comp z))
  have y := Primrec.nat_iterate (Primrec.nat_sub.comp w (Primrec.const 1)) q p
  have h := Primrec.and.comp (Primrec.not.comp (column.comp (atCell.comp u y)))
    (Primrec.beq.comp (owner_pr.comp u y) v)
  apply (Primrec.ite (Primrec.eq.comp w (Primrec.const 0)) (Primrec.const false) h).of_eq
  intro x
  change (if k x = 0 then false else
    arrived (a x) (r x) ((follow (a x) (r x))^[k x-1] (i x))) = _
  cases k x with
  | zero => rfl
  | succ n => exact (allStar_walk _ _ _ _).symm

theorem partners_pr {a : A → Graph} {r t i : A → ℕ}
    (u : Primrec a) (v : Primrec r) (w : Primrec t) (q : Primrec i) :
    Primrec fun x => partners (a x) (r x) (t x) (i x) := by
  have x := Primrec.fst (α:=A) (β:=ℕ)
  have e := Primrec.nat_lt.comp Primrec.snd (q.comp x)
  have h := walk (u.comp x) (v.comp x) (Primrec.list_length.comp (u.comp x)) Primrec.snd
  exact filter (heads_pr.comp u w) (Primrec₂.mk (Primrec.and.comp e.decide h))

theorem scan_pr : Primrec₂ scan := by
  apply Primrec₂.mk
  have a := Primrec.fst (α:=Graph) (β:=ℕ)
  have t := owner_pr.comp a Primrec.snd
  have r := parent_pr.comp a Primrec.snd
  exact Primrec.option_getD.comp (Primrec.list_getElem?.comp (heads_pr.comp a r)
    (Primrec.list_length.comp (partners_pr a r t Primrec.snd))) r

theorem cleared : Primrec (fun z : Cell => {z with goal := 0}) :=
  mk depth addr star (Primrec.const 0)

theorem forScan_pr : Primrec₂ forScan :=
  Primrec₂.mk (Primrec.list_concat.comp Primrec.fst (cleared.comp Primrec.snd))

theorem read_pr : Primrec₂ readCell := by
  apply Primrec₂.mk
  have a := Primrec.fst (α:=Graph) (β:=Cell)
  have z := Primrec.snd (α:=Graph) (β:=Cell)
  have r := scan_pr.comp (forScan_pr.comp a z) (Primrec.list_length.comp a)
  exact Primrec.ite (Primrec.eq.comp (column.comp z) (Primrec.const true))
    (cleared.comp z) (mk (depth.comp z) (addr.comp z) (star.comp z) r)

theorem push_pr : Primrec₂ push :=
  Primrec₂.mk (Primrec.list_concat.comp Primrec.fst (read_pr.comp Primrec.fst Primrec.snd))

theorem fold {B C : Type} [Primcodable B] [Primcodable C]
    {l : A → List B} {g : A → C} {f : C → B → C}
    (a : Primrec l) (b : Primrec g) (c : Primrec₂ f) :
    Primrec fun x => (l x).foldl f (g x) :=
  Primrec.list_foldl (h:=fun _ p => f p.1 p.2) a b (Primrec₂.mk
    (c.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem inspect_pr : Primrec inspect :=
  fold Primrec.id (Primrec.const []) push_pr

theorem normalize_pr : Primrec normalize := inspect_pr.comp canon_pr

theorem match_pr {a : A → Graph} {r t i j : A → ℕ}
    (u : Primrec a) (v : Primrec r) (w : Primrec t) (q : Primrec i) (e : Primrec j) :
    Primrec fun x => matchAt (a x) (r x) (t x) (i x) (j x) :=
  indexD (partners_pr u v w q) (Primrec.list_idxOf.comp e (heads_pr.comp u v)) 0

end BLBMS.PR
