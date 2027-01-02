import Compare.Focus
import Compare.ShiftLegal
/-! An earlier all-star source must pass through a column reached by a later selected entry. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


def Seen (a : Graph) (t p r : Nat) := r∈visible a t ∧ height a r=p

theorem Seen.pos (u : Seen a t p r) : r<t := (visible_mem.mp u.1).1
theorem Seen.lt (u : Seen a t p r) : p<height a t := u.2 ▸ visible_lt u.1

theorem Seen.col (u : Seen a t p r) (e : IsCol a t) : IsCol a r :=
  ⟨u.pos.trans e.bound,(visible_mem.mp u.1).2.1⟩

theorem Seen.same (u : Seen a t p r) (z : Seen a t p s) : r=s := by
  have h := visible_address u.1
  have g := visible_address z.1
  rw [show (visible a r).length=(visible a s).length from u.2.trans z.2.symm] at h
  exact Option.some.inj (h.symm.trans g)

theorem Seen.earlier (h : Seen a t p r) (g : Seen a t q s) (v : p≤q) : r≤s := by
  apply le_of_not_gt
  intro z
  have m : height a s<height a r := (visible_order g.1 h.1).mpr z
  rw [g.2,h.2] at m
  omega

theorem Seen.restrict (h : Seen a t p r) (g : Seen a t q s) (v : p<q) : Seen a s p r :=
  ⟨visible_back h.1 ((visible_order h.1 g.1).mp (show height a r<height a s by rwa [h.2,g.2]))
    g.pos.le,h.2⟩

theorem Seen.trans (h : Seen a t p r) (g : Seen a r q s) : Seen a t q s :=
  ⟨visible_trans g.1 h.1,g.2⟩

theorem seen_of_lt (u : p<height a t) : ∃ r, Seen a t p r :=
  ⟨_,List.getElem_mem u,visible_number u⟩

theorem seen_reached (A : Coherent a) (c : IsCol a t) (z : Seen a t p r)
    (b : x∈heads a t) (e : y∈heads a t) (l : x≤y) (d : Decodes a y p) :
    ∃ w o, Ray a x r w o := by
  obtain ⟨q,v,h,w,o,g⟩ := d.parentOf A.toForm (c.head e)
  rw [owner_equal e] at v
  have h' := z.same ⟨v,h⟩
  subst q
  rcases lt_or_eq_of_le l with l|rfl
  · obtain ⟨u,s,H,_⟩ := A.previous g c e b l
    exact ⟨u,s,H⟩
  exact ⟨w,o,g⟩

theorem split_star (A : Coherent a) (c : IsCol a t) (z : Seen a t p r)
    (v : Seen a t q s) (u : q≤p)
    (b : x∈heads a t) (e : y∈heads a t) (l : x≤y) (d : Decodes a y p)
    (f : Ray a x s j true) :
    ∃ w, w∈heads a r ∧ Ray a x r w true ∧ Ray a w s j true := by
  obtain ⟨w,o,g⟩ := seen_reached A c z b e l d
  obtain ⟨rfl,h⟩ := g.split_on A.toForm f (v.earlier z u)
  have m := g.targetHead A.toForm (c.head b)
  refine ⟨w,g.finish.position.resolve_left ?_,g,h⟩
  intro a'
  exact m.not_col (a'.symm ▸ z.col c)

theorem decodes_star (A : Form a) (c : IsCol a t) (z : Seen a t p r)
    (b : x∈heads a t) (f : Ray a x r w true) : Decodes a x p := by
  rw [←z.2]
  exact Decodes.of_star A (c.head b) f (by rw [owner_equal b];exact z.pos)

theorem star_before (A : Form a) (c : IsCol a t) (z : Seen a t p r)
    (b : x∈heads a t) (f : Ray a x r w true) : past a w≤t := by
  have v := f.marked_before A (c.head b) (by rw [owner_equal b];exact z.pos.ne')
  rwa [owner_equal b] at v

end ScanRead
end BLBMS
