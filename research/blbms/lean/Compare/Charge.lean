import Compare.Ledger
/-! Adding a final key to a prefix below a boundary. Equality is possible only for the last key of a newly consumed block. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


variable {α β : WithTop Key}

theorem singleton_bound (h : ∀ z∈W, α≤z) :
    [α] ≤ W++[α] := by
  cases W with
  | nil => exact le_rfl
  | cons y Y =>
    rcases lt_or_eq_of_le (h y (by simp)) with l|l
    · exact le_of_lt (List.cons_lt_cons_iff.2 (.inl l))
    subst y
    have v : [] < Y++[α] := by
      cases Y <;> exact List.nil_lt_cons _ _
    exact le_of_lt (List.cons_lt_cons_iff.2 (.inr ⟨rfl,v⟩))

theorem equal_letter (h : ∀ z∈W, α≤z) (l : L<W++[α]) :
    L.takeWhile (fun y => decide (α≤y)) ++ [α] ≤ W++[α] := by
  induction W generalizing L with
  | nil =>
    cases L with
    | nil => exact le_rfl
    | cons z L =>
      rcases List.cons_lt_cons_iff.mp l with a|⟨_,a⟩
      · rw [List.takeWhile_cons,if_neg (by simp [not_le.mpr a])]

      exact (List.not_lt_nil _ a).elim
  | cons z W ih =>
    cases L with
    | nil => exact singleton_bound h
    | cons y L =>
      rw [List.takeWhile_cons]
      split
      · rcases List.cons_lt_cons_iff.mp l with v|⟨v,b⟩
        · exact le_of_lt (List.cons_lt_cons_iff.2 (.inl v))
        subst y
        rcases lt_or_eq_of_le (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)) b) with r|r
        · exact le_of_lt (List.cons_lt_cons_iff.2 (.inr ⟨rfl,r⟩))
        rw [List.cons_append,r]
        exact le_rfl

      exact singleton_bound h

theorem equal_nu (h : Noninc L) (v : L<nu (W++[α])) :
    nu (L++[α])≤nu (W++[α]) := by
  rw [nu_append_singleton,nuStep_eq_takeWhile (nu_noninc _)] at v ⊢
  rw [nu_of_noninc h,nu_append_singleton,nuStep_eq_takeWhile (nu_noninc _)]
  apply equal_letter _ v
  intro y m
  exact of_decide_eq_true (mem_takeWhile_imp_of (p:=fun t => decide (α≤t)) m)

theorem add_bound (l : mass r V<mass t (U++[(p,H)])) (h : key r J≤key t H) :
    mass r (V++[(q,J)])≤mass t (U++[(p,H)]) ∧
      (key r J<key t H → mass r (V++[(q,J)])<mass t (U++[(p,H)])) := by
  have w : mass t (U++[(p,H)])=nu (keys t U++[key t H]) := by simp [mass]
  have g : mass r (V++[(q,J)])=nu (mass r V++[key r J]) := by
    simp [mass,nu_append_nu]
  rw [w] at l ⊢
  rw [g]
  have f := fun j : key r J<key t H => nu_append_lt mass_sorted l j
  refine ⟨?_,f⟩
  rcases lt_or_eq_of_le h with k|k
  · exact (f k).le
  rw [k]
  exact equal_nu mass_sorted l

end ScanRead
end BLBMS
