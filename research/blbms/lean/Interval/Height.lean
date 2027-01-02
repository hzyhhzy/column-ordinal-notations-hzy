import Interval.Lookup
import Interval.Replace
/-! A height in a legal term has no empty columns at any depth. Both translations act on it as a pure shift. -/
open BTBMS BTBMS.Scan BTBMS.Closure
namespace BLBMS.Interval
set_option autoImplicit false
variable {p q r s k n m i j t d b c l : Nat} {w : Bool} {E F G H J K Z : Forest}
  {P Q U V W : Column} {X Y A B L : List Column} {C T : ColAddr}
  {sd : StopData} {rd : RootData} {π : List (Nat × Nat)}


def Pure (m : Nat) (w : Bool) (Q : Column) : Prop :=
  ∀ p H, (p,H) ∈ Q → raiseF w m H=shift 0 m H

theorem pure_entry_aux (d : CondI E) {e : EntryAddr} (v : E.entryAt e=some (p,H))
    (l : sizeOf H<k) : raiseF w m H=shift 0 m H := by
  induction k generalizing e p H with
  | zero => omega
  | succ k ih =>
    by_cases j : H=Tree.empty
    · rw [j];rfl
    have g := d e ((Tree.mem_entryAddrs_iff _ _).mpr (by simp [v])) p H v j
    obtain ⟨X⟩ := H
    rw [raise_node,rcols_map,shift,Tree.map,treeMapCols_eq_map]
    congr 1
    apply List.map_congr_left
    intro Q a
    obtain ⟨q,F,U,b,_⟩ := g Q a
    rw [row_ne (by simp [b]),raise_row_map,treeMapCol_eq_map]
    apply List.map_congr_left
    rintro ⟨r,G⟩ c
    have u := List.sizeOf_lt_of_mem c
    have y := List.sizeOf_lt_of_mem a
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp a
    obtain ⟨t,ht⟩ := List.mem_iff_getElem?.mp c
    have z : E.entryAt ⟨⟨e.heightPath,i⟩,t⟩=some (r,G) := by
      have f : E.forestAt e.heightPath=some (.node X) := by rw [Tree.forestAt_heightPath,Tree.heightAt,v];rfl
      simp only [Tree.entryAt,Tree.colAt,f,Option.bind_some,Tree.cols,hi,ht]
    have l' : sizeOf G<k := by
      simp only [Tree.node.sizeOf_spec,Prod.mk.sizeOf_spec] at u l
      omega
    have eq := ih z l'
    change (r+m,raiseF w m G)=(shiftVal 0 m r,shift 0 m G)
    rw [eq,shiftVal,if_pos (Nat.zero_le r)]

theorem pure_col (d : CondI E) (v : E.colAt C=some Q) : Pure m w Q := by
  intro p H a
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp a
  have e : E.entryAt ⟨C,i⟩=some (p,H) := by simp [Tree.entryAt,v,hi]
  exact pure_entry_aux d e (Nat.lt_succ_self _)

theorem pure_query (d : CondI E) (v : stopData E=some sd) : Pure m w sd.Q :=
  fun p H a => pure_col d (stopData_spec v).1 p H (List.mem_append_left _ a)

def raw (x : Nat) (Q : Column) := Q.map (fun z => relKey x z.2)
theorem raw_raise (u : Pure m w Q) :
    raw (t+m) (raiseRow w m Q)=(raw t Q).map (kappa 0 m 1) := by
  simp only [raw,raise_row_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨p,H⟩ a
  simp only [Function.comp,u p H a]
  simpa using relKey_shift 0 m 1 t (Nat.zero_le _) H

theorem raised_cursor (g : Pure m w Q) (v : Pure m w U) :
    cursor (raw (r+m) (raiseRow w m Q)) (raw (t+m) (raiseRow w m U)) =
      cursor (raw r Q) (raw t U) := by
  rw [raw_raise g,raw_raise v,cursor_map (kappa_strictMono ..)]
#print axioms raised_cursor

end BLBMS.Interval
