import Writer

namespace WBM
open WBM.Control
namespace Cursor

def Fresh (z : Cursor) := ∀ i, z.low i≤z.w.length ∧ Born (atCol (history z.w) (z.low i))
theorem Fresh.push {z : Cursor} (ok : z.Fresh) (i : Nat) (c : Cell) :
    z.low i≤(c::z.w).length ∧ Born (atCol (history (c::z.w)) (z.low i)) := by
  obtain ⟨small,b⟩ := ok i
  refine ⟨Nat.le_succ_of_le small,?_⟩
  change Born (atCol (c.control::history z.w) (z.low i))
  rw [col_prior _ (by simpa using small)]
  exact b

theorem Fresh.put {z : Cursor} (ok : z.Fresh) (c : Cell) :
    (z.put c).Fresh := fun i => ok.push i c

theorem Fresh.advance {z : Cursor} (ok : z.Fresh) (c : Cell) :
    (z.advance c).Fresh := fun i => ok.push i c

theorem Fresh.remember {z : Cursor} (ok : z.Fresh) (o : Nat) (c : Cell)
    (r : Reset z.w c) : (z.remember o c).Fresh := by
  intro i
  simp only [Cursor.remember]
  split
  · have e : z.w.length+1=(history (c::z.w)).length := by simp
    rw [e,col_self,hist_length]
    exact ⟨Nat.le_refl _,r.born⟩
  · exact ok.push i c

end Cursor

namespace Plan
noncomputable section

structure Inv (P : Plan) (s : Nat) (z : Cursor) : Prop where
  left : Left z.w
  fresh : z.Fresh
  active : 2≤P.a.q → 0<s → Run P.a P.t z.w z.last
  idle : P.a.q<2 → Idle P.a P.t z.w

variable {P : Plan} {s : Nat} {z : Cursor}

theorem Inv.back (ok : P.Inv s z) (len : z.w.length=P.t.length+s)
    (first : 0<s) (large : 2≤P.a.q) {v : Key} (e : Selected P.a P.t v) :
    P.Inv (s+1) (z.put (P.backCell z v)) :=
  ⟨⟨ok.left,P.back_left e z (by omega)⟩,ok.fresh.put _,
    fun h _ => (ok.active h first).back (P.returned e z),fun h => False.elim (by omega)⟩

theorem Inv.lower (ok : P.Inv s z) {c : Cell} (first : 2≤P.a.q → 0<s)
    (small : c.d<P.a.d) (age : ∀ i ∈ c.parents, i≤z.w.length)
    (r : 2≤c.q → Reset z.w c)
    {v : Cursor} (fresh : v.Fresh) (eq : v.w=c::z.w) (keep : v.last=z.last) :
    P.Inv (s+1) v := by
  refine ⟨eq ▸ (show Left (c::z.w) from ⟨ok.left,age⟩),fresh,?_,?_⟩
  · intro h _
    rw [eq,keep]
    exact (ok.active h (first h)).lower small r
  · intro h
    rw [eq]
    exact (ok.idle h).lower small r

theorem Inv.down (ok : P.Inv s z) (first : 2≤P.a.q → 0<s) :
    P.Inv (s+1) (z.remember (P.offset s) (P.downCell s z)) := by
  have pos := P.pos
  have small : (P.downCell s z).d<P.a.d := by
    change P.a.d-1<P.a.d; omega
  have v := ok.fresh (P.offset s)
  have reset : Reset z.w (P.downCell s z) :=
    ⟨rfl,marker_diag _ _,v.2⟩
  apply ok.lower first small _ (fun _ => reset)
    (ok.fresh.remember _ _ reset) rfl rfl
  intro i mem
  have eq : i=z.low (P.offset s) := (List.mem_replicate.mp mem).2
  rw [eq]; exact v.1

theorem Inv.flat (ok : P.Inv s z) (first : 2≤P.a.q → 0<s) :
    P.Inv (s+1) (z.put blank) :=
  ok.lower (c:=blank) first P.pos (fun i mem => by cases mem)
    (fun h => False.elim (by change 2≤0 at h; omega)) (ok.fresh.put _) rfl rfl

theorem Inv.more (ok : P.Inv s z) (first : 2≤P.a.q → 0<s)
    (age : ∀ i ∈ P.copyList s, i≤z.w.length) :
    P.Inv (s+1) (z.advance (P.nextCell s z)) := by
  refine ⟨⟨ok.left,age⟩,ok.fresh.advance _,?_,?_⟩
  · intro h _
    have rows : (P.nextCell s z).q<P.a.q :=
      Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)
    exact (ok.active h (first h)).more (c:=P.nextCell s z) rfl rows rfl rfl (marker_diag _ _)
  · intro h
    have rows : (P.nextCell s z).q<2 :=
      Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)
    exact (ok.idle h).same (c:=P.nextCell s z) rfl rows

theorem Inv.start (ok : P.Inv s z) (base : z.w=P.t)
    (age : ∀ i ∈ P.copyList s, i≤z.w.length) :
    P.Inv (s+1) (z.advance (seam P.a (P.copyList s))) := by
  refine ⟨⟨ok.left,age⟩,ok.fresh.advance _,?_,?_⟩
  · intro h _
    simp only [Cursor.advance,base]
    exact .first _
  · intro h
    simp only [Cursor.advance,base]
    exact .same .erase (c:=seam P.a (P.copyList s)) rfl (by change P.a.q-1<2; omega)

theorem invariant (P : Plan) (s : Nat) : P.Inv s (P.build s) := by
  induction s with
  | zero =>
    refine ⟨P.ok.1,?_,fun _ h => False.elim (by omega),fun _ => .erase⟩
    intro i
    change 0≤P.t.length ∧ Born (atCol (history P.t) 0)
    rw [col_zero]; exact ⟨Nat.zero_le _,.empty⟩
  | succ s ih =>
    rw [build,write]
    split
    · rename_i off
      have age : ∀ i ∈ P.copyList s, i≤(P.build s).w.length := by
        intro i mem
        rw [len]
        have := P.copy_prior off _ mem
        unfold addr at this; omega
      unfold ordinary
      split
      · rename_i h
        exact ih.start (by rw [h.1]; rfl) age
      · rename_i no
        have first : 2≤P.a.q → 0<s := fun h =>
          Nat.pos_of_ne_zero (fun e => no ⟨e,.inl h⟩)
        split
        · split
          · exact ih.flat first
          · exact ih.down first
        · exact ih.more first age
    · rename_i late
      have hs : 0<s := Nat.pos_of_ne_zero fun h =>
        late (by simpa [h,offset] using P.L.positive)
      have large : 2≤P.a.q := Nat.le_of_not_lt
        (fun h => late (P.quiet (s:=s) h).1)
      exact ih.back (P.len s) hs large (directory_ok (List.get_mem ..))

end
end Plan
end WBM
