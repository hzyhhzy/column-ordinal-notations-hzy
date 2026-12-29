import BLBMS.Scripts
import Mathlib.Computability.Primrec.List

/-! Number codes for the public step relation. Every input to the
program is unrestricted. The only fuel is part of a certificate, and
there is no primitive recursive upper bound assumption on completion. -/
namespace BLBMS

def cellEquiv : Cell ≃ ℕ × ℕ × Bool × ℕ where
  toFun z := (z.depth,z.addr,z.star,z.goal)
  invFun p := ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance cellCode : Primcodable Cell := Primcodable.ofEquiv _ cellEquiv

namespace PR
variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

theorem fields : Primrec cellEquiv := Primrec.of_equiv
theorem build : Primrec cellEquiv.symm := Primrec.of_equiv_symm
theorem depth : Primrec Cell.depth := Primrec.fst.comp fields
theorem addr : Primrec Cell.addr := Primrec.fst.comp (Primrec.snd.comp fields)
theorem star : Primrec Cell.star := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp fields))
theorem goal : Primrec Cell.goal := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp fields))

theorem mk {d r g : A → ℕ} {s : A → Bool} (u : Primrec d) (v : Primrec r)
    (w : Primrec s) (t : Primrec g) :
    Primrec fun x => Cell.mk (d x) (r x) (s x) (g x) :=
  build.comp (u.pair (v.pair (w.pair t)))

theorem col_pr : Primrec col :=
  mk Primrec.id (Primrec.const 0) (Primrec.const false) (Primrec.const 0)

theorem head_pr : Primrec₂ (fun d r => head d r) :=
  Primrec₂.mk (mk Primrec.fst Primrec.snd (Primrec.const false) (Primrec.const 0))

theorem column : Primrec Cell.column :=
  Primrec.beq.comp (Primrec.nat_mod.comp depth (Primrec.const 2)) (Primrec.const 0)

theorem atCell : Primrec₂ cell :=
  Primrec₂.mk (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const default))

theorem indexD {l : A → List B} {i : A → ℕ} (a : Primrec l) (b : Primrec i) (d : B) :
    Primrec fun x => (l x)[i x]?.getD d :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp a b) (Primrec.const d)

theorem natRange : Primrec₂ (fun i j => List.range' i j) := by
  apply Primrec₂.mk
  have add : Primrec₂ (fun p : ℕ × ℕ => fun x : ℕ => p.1+x) :=
    Primrec₂.mk (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.snd) add).of_eq
    fun _ => List.range'_eq_map_range.symm

theorem interval_pr : Primrec₂ interval :=
  Primrec₂.mk (natRange.comp Primrec.fst (Primrec.nat_sub.comp Primrec.snd Primrec.fst))

theorem part_pr {a : A → Graph} {i j : A → ℕ}
    (x : Primrec a) (l : Primrec i) (u : Primrec j) :
    Primrec fun t => part (a t) (i t) (j t) :=
  Primrec.list_take.comp (Primrec.nat_sub.comp u l) (Primrec.list_drop.comp l x)

theorem find {l : A → List B} {p : A → B → Bool}
    (a : Primrec l) (b : Primrec₂ p) : Primrec (fun x => (l x).find? (p x)) :=
  (Primrec.list_getElem?.comp a (Primrec.list_findIdx a b)).of_eq
    (fun _ => List.find?_eq_getElem?_findIdx.symm)

theorem filter {l : A → List B} {p : A → B → Bool}
    (a : Primrec l) (b : Primrec₂ p) : Primrec (fun x => (l x).filter (p x)) := by
  let step := fun x (t : B × List B) => if p x t.1 then t.1 :: t.2 else t.2
  have w : Primrec₂ step := Primrec₂.mk
    (Primrec.ite (Primrec.eq.comp (b.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const true))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr a (Primrec.const []) w).of_eq
  intro x
  induction l x with
  | nil => rfl
  | cons v vs ih => rw [List.foldr_cons,List.filter_cons,ih]

theorem any {l : A → List B} {p : A → B → Bool}
    (a : Primrec l) (b : Primrec₂ p) : Primrec (fun x => (l x).any (p x)) := by
  let step := fun x (t : B × Bool) => p x t.1 || t.2
  have w : Primrec₂ step := Primrec₂.mk
    (Primrec.or.comp (b.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr a (Primrec.const false) w).of_eq
  intro x
  induction l x with
  | nil => rfl
  | cons v vs ih => rw [List.foldr_cons,List.any_cons,ih]

theorem all {l : A → List B} {p : A → B → Bool}
    (a : Primrec l) (b : Primrec₂ p) : Primrec (fun x => (l x).all (p x)) := by
  let step := fun x (t : B × Bool) => p x t.1 && t.2
  have w : Primrec₂ step := Primrec₂.mk
    (Primrec.and.comp (b.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))
  apply (Primrec.list_foldr a (Primrec.const true) w).of_eq
  intro x
  induction l x with
  | nil => rfl
  | cons v vs ih => rw [List.foldr_cons,List.all_cons,ih]

theorem seed_pr : Primrec seed := by
  have n : Primrec (fun p : ℕ × ℕ => 2*p.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  have body : Primrec₂ (fun (_ : ℕ) (j : ℕ) =>
      [col (2*j),head (2*j+1) j false (2*j)]) :=
    Primrec₂.mk (Primrec.list_cons.comp (col_pr.comp n)
      (Primrec.list_cons.comp (mk (Primrec.succ.comp n) Primrec.snd (Primrec.const false) n)
        (Primrec.const [])))
  exact Primrec.list_cons.comp (Primrec.const (col 0)) (Primrec.list_flatMap Primrec.list_range body)

theorem forget_pr : Primrec forget :=
  Primrec.list_map Primrec.id (Primrec₂.mk
    (mk (depth.comp Primrec.snd) (addr.comp Primrec.snd) (star.comp Primrec.snd) (Primrec.const 0)))

theorem start_pr : Primrec start := forget_pr.comp seed_pr

end PR
end BLBMS
