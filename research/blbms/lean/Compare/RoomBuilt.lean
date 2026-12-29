import Compare.SeedRoom
import Compare.AuxRead
/-! Every number of repeats is the completion of an actual child of the single fixed shell. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


namespace SeedRoom

def Multiple (b : Graph) (k : Nat) (f : Nat → Nat) :=
  Built (group.copies (k+1)) b group.v f

theorem built (N : AllNext) (k : Nat) :
    ∃ b f, Smaller shell b ∧ Multiple b k f := by
  obtain ⟨b,q,d⟩ := holder.raw exposed N 5 (by decide) k
  have u : rawFS shell k=group.copies (k+1) := by
    simp only [rawFS,show (cell shell (shell.length-1)).depth=2 by decide,
      show (cell shell (shell.length-1)).column=true by decide,
      show (2==0)=false by decide,Bool.false_eq_true,if_false,if_true]
    rw [Special.raw,show (specialData shell).extra=1 by decide]
  rw [u] at d
  obtain ⟨f,h⟩ := ready.build d q.ok
  exact ⟨b,f,q,h⟩

abbrev core := group.proto

theorem row : IsCol core 1 := ⟨by decide,by decide⟩

theorem markTwo : 2∈heads core 1 := by decide +kernel

theorem inner : IsCol core 3 := ⟨by decide,by decide⟩

theorem markFour : 4∈heads core 3 := by decide +kernel

theorem view (D : Multiple b k f) : Same core b 5 := by
  have p := ready.initial k
  rw [ready.proto_len] at p
  exact p.trans D.same

theorem rowB (D : Multiple b k f) : IsCol b 1 := (view D).key.col (by decide) row

theorem htB (D : Multiple b k f) : height b 1=1 :=
  ((view D).key.height (by decide : 1<5)).symm.trans (by decide)

theorem htA (D : Multiple b k f) : height b 0=0 :=
  ((view D).key.height (by decide : 0<5)).symm.trans (by decide)

theorem rootA (D : Multiple b k f) : past b 0=1 :=
  ((view D).key.past_eq (by decide : past core 0 < 5)).symm.trans (by decide)

theorem read (D : Multiple b k f) (v : PickHeads b 1 1 Q) :
    Picks b (.node [[],Q]) := by
  have M := (view D).key
  refine PickCols.cons (M.col (by decide : 0<5) ⟨by decide,by decide⟩)
    ((M.depth (by decide : 0<5)).symm.trans (by decide)) .nil ?_
  rw [rootA D]
  exact .cons (rowB D) ((M.depth (by decide : 1<5)).symm.trans (by decide)) v .nil

end SeedRoom

end BLBMS
