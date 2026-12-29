import Compare.Queries
/-! Every InL forest passes the recursive active tests. Keep the occurrence of the current suffix explicit for later use at a first disagreement. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}

open BTBMS.Closure
variable {C T : ColAddr}

def SuffixAt (E : Forest) (C : ColAddr) (X : List Column) : Prop :=
  ∃ H, E.forestAt C.path = some H ∧ H.cols.drop C.col = X

theorem root_suffix (E : Forest) : SuffixAt E root E.cols := ⟨E,rfl,rfl⟩

theorem SuffixAt.first (h : SuffixAt E C (Q::X)) : E.colAt C=some Q := by
  obtain ⟨H,g,u⟩ := h
  rw [Tree.colAt,g,Option.bind_some]
  have z := congrArg (fun l : List Column => l[0]?) u
  simpa using z

theorem SuffixAt.next (h : SuffixAt E C (Q::X)) : SuffixAt E (after C) X := by
  obtain ⟨H,g,u⟩ := h
  exact ⟨H,g,by change H.cols.drop (C.col+1)=X;rw [←List.drop_drop,u];rfl⟩

theorem child_suffix (e : E.colAt C=some (U++(p,H)::V)) :
    SuffixAt E (inside C U.length) H.cols := by
  refine ⟨H,?_,rfl⟩
  change E.forestAt (EntryAddr.heightPath ⟨C,U.length⟩)=some H
  rw [Tree.forestAt_heightPath,Tree.heightAt,at_entry e];rfl

theorem child_begins (g : CondI E) (e : E.colAt C=some (U++(p,H)::V)) :
    ∀ Q∈H.cols, Begins (some (C.num 0)) Q := by
  intro Q h r b
  cases b
  have z := at_entry e
  have m := (Tree.mem_entryAddrs_iff E ⟨C,U.length⟩).2 (by simp [z])
  exact g _ m p H z (by rintro rfl;exact List.not_mem_nil h) Q h

mutual
theorem to_cols (g : InL E) {C : ColAddr} {D : Stack} {o : Option Nat} {X : List Column}
    (a : Align E C D) (f : SuffixAt E C X) (u : ∀ Q∈X, Begins o Q) :
    LegalCols D (C.num 0) o X := by
  match X with
  | [] => exact .nil
  | Q::X =>
    refine .cons (u Q (by simp)) (to_heads g (U:=[]) a f.first) ?_
    rw [←after_num]
    exact to_cols g (a.next f.first) f.next fun T h => u T (by simp [h])
termination_by sizeOf X
decreasing_by all_goals (simp <;> omega)

theorem to_heads (g : InL E) {C : ColAddr} {D : Stack} {U Q : Column}
    (a : Align E C D) (f : E.colAt C=some (U++Q)) :
    LegalHeads D (C.num 0) U Q := by
  match Q with
  | [] => exact .nil
  | (p,.node Y)::Q =>
    refine .cons (a.pass g f) ?_ (to_heads g a (by simpa using f))
    rw [←inside_num (k:=U.length)]
    exact to_cols g (a.child f) (child_suffix f) (child_begins g.2.1 f)
termination_by sizeOf Q
decreasing_by all_goals (simp [Tree.cols] <;> omega)
end

theorem legal_of_inL (g : InL E) : Legal E :=
  to_cols g (o:=none) (initial E) (root_suffix E) (by simp [Begins])

theorem legal_std (h : IsStd E) : Legal E := legal_of_inL (std_inL h)

#print axioms legal_std

end ScanRead
end BLBMS
