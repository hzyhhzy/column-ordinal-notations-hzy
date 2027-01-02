import Interval.Transfer
/-! An outer column closing directly at a root with an empty column or an empty query. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def cap (A : List Column) (P : Column) (X : List Column) (Q : Column) : Forest :=
  .node ((A++P::X)++[Q++[(A.length,Tree.empty)]])

def capStop (A X : List Column) (Q : Column) : StopData :=
  ⟨0,⟨[],A.length+(X.length+1)⟩,A.length+(X.length+1),A.length,Q⟩

def capRoot (A : List Column) : RootData := ⟨0,A.length,⟨[],A.length⟩,false,0⟩

theorem cap_stop : stopData (cap A P X Q)=some (capStop A X Q) := by
  rw [stopData,stopDataBody,cap,stopF_snoc,if_pos rfl]
  simp [capStop,ColAddr.num]

theorem cap_resolve :
    (capStop A X Q).col.resolve 0 (capStop A X Q).r=some (capRoot A).col := by
  simp [capStop,capRoot,ColAddr.resolve,ColAddr.resolveAux]

theorem cap_kind : stepKind (cap A P X Q)=some .ordinary :=
  (stepKind_ordinary_iff _).mpr ⟨_,_,cap_stop,rfl,cap_resolve⟩

theorem cap_at :
    (cap A P X Q).cols[A.length]?=some P := by
  simp only [cap,Tree.cols,List.append_assoc,List.cons_append]
  rw [List.getElem?_append_right (by omega),Nat.sub_self];rfl

theorem cap_col : (cap A P X Q).colAt (capRoot A).col=some P := by
  exact cap_at (A:=A) (P:=P) (X:=X) (Q:=Q)

theorem cap_data (h : P=[] ∨ Q=[]) : rootData (cap A P X Q)=some (capRoot A) := by
  rw [rootData_eq_of_stopData cap_stop,if_pos cap_kind,cap_resolve,Option.map_some]
  have a : (A.length+1 == (cap A P X Q).cols.length)=false := by
    simp [cap,Tree.cols]
  have s : (cap A P X Q).forestAt (capRoot A).col.path=some (cap A P X Q) := rfl
  rw [rootOf]
  simp only [s,Option.getD_some,show (capRoot A).col.col=A.length from rfl,cap_at,a]
  rcases h with h|h <;> subst_vars <;>
    simp [capRoot,capStop,cursor,cursor_nil_right]

theorem cap_out (u : IsStd (cap A P X Q)) (h : P=[] ∨ Q=[]) (n : Nat) :
    BTBMS.expand (cap A P X Q) n=some (.node ((A++P::X)++
      (ordLoop (ordStep (capStop A X Q) (capRoot A) (cap A P X Q) P) n Tree.empty).cols)) := by
  rw [step_out u (by simp [cap,Tree.empty]) cap_kind cap_stop (cap_data h)]
  simp only [ordZ,cap_col,Option.getD_some,show (capRoot A).cursor=0 from rfl,List.drop_zero]
  change some (replaceAt 0 0 (ordLoop (ordStep _ _ (cap A P X Q) P) n Tree.empty) 0
    (.node ((A++P::X)++[Q++[(A.length,Tree.empty)]])))=_
  rw [ker_replaceAt_zero_zero _ _ (by simp),List.dropLast_concat]
#print axioms cap_out

end BLBMS.Interval
