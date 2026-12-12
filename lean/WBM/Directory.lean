import Offers

/-! A mathematical definition of the sorted directory. The implementation
    evaluates the same path conditions by dynamic programming. -/
namespace WBM
open WBM.Control
noncomputable section
open Classical

def universeList (d n : Nat) : List Triple :=
  (List.range (d+1)).flatMap fun k =>
    (List.range (n+1)).flatMap fun i => (List.range (n+1)).map fun j => (k,i,j)

def encode (d n : Nat) (m : Wire) : Table :=
  (universeList d n).filter fun e => decide (m e.1 e.2.1 e.2.2)

/-- Every offered table is stored on a column, or has the shape
    "identity before a mark plus at most one pair". -/
def repertoire (d : Nat) (w : Word) : List Table :=
  let enc := encode d w.length
  ((w.map fun c => enc c.m) ++
    (List.range (w.length+1)).flatMap fun p =>
      (universeList d w.length).map fun e =>
        enc (extraTable d w p e.1 e.2.1 e.2.2)).eraseDups

def tripleLt (u v : Triple) : Bool :=
  if u.1 != v.1 then decide (u.1<v.1)
  else if u.2.1 != v.2.1 then decide (u.2.1<v.2.1) else decide (u.2.2<v.2.2)

def keyLe (v w : Key) : Bool :=
  if v.t != w.t then decide (v.t<w.t)
  else if v.data != w.data then v.data.lex w.data tripleLt else decide (v.z≤w.z)

def directory (x : Cell) (t : Tape) : List Key :=
  if 2≤x.d ∧ 2≤x.q then
    let w := history (x::t)
    let tabs := repertoire x.d w
    let keys := (List.range w.length).flatMap fun b =>
      tabs.flatMap fun m => (List.range (w.length+1)).map fun z => Key.mk b m z
    (keys.mergeSort keyLe).filter fun v => decide (Selected x t v)
  else []

theorem directory_ok {x t v} (mem : v ∈ directory x t) : Selected x t v := by
  unfold directory at mem
  split at mem
  · exact of_decide_eq_true (List.mem_filter.mp mem).2
  · contradiction

theorem directory_nil {x : Cell} (t : Tape) (h : x.q<2) : directory x t=[] := by
  simp [directory,show ¬2≤x.q by omega]

theorem raw_stored {w b m} (r : Raw w b m) : ∃ c ∈ w, m=c.m := by
  induction r with
  | @head w c => exact ⟨c,by simp,rfl⟩
  | @base w c u m old ih =>
    obtain ⟨v,e,rfl⟩ := ih
    exact ⟨v,List.mem_cons_of_mem _ (List.mem_of_mem_drop e),rfl⟩

theorem in_universe {d n k i j : Nat} (a : k≤d) (b : i≤n) (c : j≤n) :
    (k,i,j) ∈ universeList d n := by
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le a),
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le b),
    List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le c),rfl⟩⟩⟩

theorem Offer.bound {d w b m p} (e : Offer d w b m p) : p≤w.length := by
  cases e with
  | raw => exact Nat.zero_le _
  | marked _ _ h _ _ _ => exact mark_le h

theorem Offer.encoded {d w b m p} (e : Offer d w b m p) :
    encode d w.length m ∈ repertoire d w := by
  unfold repertoire
  apply List.mem_eraseDups.mpr
  apply List.mem_append.mpr
  cases e with
  | raw r =>
    obtain ⟨c,mem,rfl⟩ := raw_stored r
    exact .inl (List.mem_map.mpr ⟨c,mem,rfl⟩)
  | @marked k p u v lev _ h _ old args =>
    right
    apply List.mem_flatMap.mpr
    refine ⟨p,List.mem_range.mpr (Nat.lt_succ_of_le (mark_le h)),?_⟩
    apply List.mem_map.mpr
    refine ⟨(k,u,v),in_universe (by omega) ?_ ?_,rfl⟩
    · rcases args with ⟨_,rfl,_⟩|⟨_,ub,_⟩
      · exact Nat.zero_le _
      · exact Nat.le_trans ub.le (Nat.le_of_lt old)
    · rcases args with ⟨_,_,rfl⟩|⟨_,_,vw⟩
      · exact Nat.zero_le _
      · exact vw.le

theorem directory_complete {x : Cell} {t v} (hd : 2≤x.d) (hq : 2≤x.q)
    (valid : Selected x t v)
    (canonical : encode x.d (history (x::t)).length v.data.rel=v.data) :
    v ∈ directory x t := by
  obtain ⟨p,offer,_,_,z⟩ := valid.select
  have tab := offer.encoded
  rw [canonical] at tab
  have lt : v.t<(history (x::t)).length := by simpa using valid.left
  have le : v.z≤(history (x::t)).length := by
    unfold Carries at z
    split at z
    · rcases z with g|g
      · exact g.1.le
      · exact Nat.le_of_eq g.2
    · rw [z]
      exact offer.bound
  unfold directory
  rw [if_pos ⟨hd,hq⟩]
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true valid⟩
  rw [List.mem_mergeSort]
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr lt,List.mem_flatMap.mpr
    ⟨_,tab,List.mem_map.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le le),rfl⟩⟩⟩

end
end WBM
