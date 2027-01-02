import Compare.Leading
/-! A fresh physical head at the old position. The common left context identifies every already closed body. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


/-- Old right ancestors may have been cleared in u. The position itself
is present in the third graph b with a possibly different address. -/
structure Replaced (a b u : Graph) (i : Nat) : Prop where
  start : Healthy a
  result : Healthy b
  source : IsHead a i
  target : i ∈ heads b (owner a i)
  prefixClip : Clip a u
  size : u.length=i+1
  same : Same u b i

namespace Replaced
variable {u : Graph} (D : Replaced a b u i)
include D

theorem lastIn : i<u.length := by rw [D.size];omega

theorem kept : Keeps a b i :=
  (D.prefixClip.keeps D.start.1.toForm D.lastIn).append D.same
    (D.prefixClip.form D.start.1.toForm)

theorem old : Window a b i := D.kept.toWindow

theorem fresh : IsHead b i :=
  (D.old.col (D.source.attached D.start.1.scope).1
    (D.source.ownerCol D.start.1.scope)).head D.target

theorem final_eq : (cell a i).depth=(cell b i).depth := by
  rw [(head_spec.mp (D.source.at_owner D.start.1.scope)).2,(head_spec.mp D.target).2,
    D.old.depth (D.source.attached D.start.1.scope).1]

theorem through (e : IsHead a x) (l : past a x≤i) : past b x≤i := by
  rcases Nat.eq_or_lt_of_le l with f|w
  · have v := past_gt e.bound
    have q : x<i := by omega
    have k : past a x<a.length := f ▸ D.source.bound
    have y := past_depth k
    rw [f,D.final_eq,D.old.depth q] at y
    exact past_min q D.fresh.bound y
  rw [←D.old.past_eq w];exact l

theorem ray {ε : Bool} (l : past a x≤i) (R : Ray a x r y ε) : Ray b x r y ε := by
  have p := Nat.lt_of_le_of_lt l D.lastIn
  have h := past_gt R.source
  obtain ⟨d,Q,_,v⟩ := D.prefixClip.path D.start.1.toForm R (Nat.lt_trans h p)
  rw [v p] at Q
  exact D.same.ray (D.prefixClip.form D.start.1.toForm) Q (Nat.lt_of_lt_of_le h l)

theorem previous (e : IsHead a x) (l : past a x≤i) : Iso a x b x (IsMap id) := by
  have z := Nat.lt_of_le_of_lt l D.lastIn
  have k := D.prefixClip.closed D.start.1.toCoherent e z
  have J := D.same.whole (D.prefixClip.coherent D.start.1.toCoherent)
    D.result.1.toCoherent (D.prefixClip.head (Nat.lt_trans (past_gt e.bound) z) e)
    (by rw [←D.prefixClip.past_eq z];exact l) (D.through e l)
  apply (k.skeleton.simple.trans J.skeleton.simple (D.prefixClip.form D.start.1.toForm)).imp
  rintro _ _ ⟨_,u,v⟩
  exact Eq.trans u v

theorem front : BorderTable a b i i (fun x => x≤i) id := by
  have p : ∀ ⦃x⦄, x≤i → IsHead a x → IsHead b x := by
    intro x u v
    rcases Nat.eq_or_lt_of_le u with rfl|k
    · exact D.fresh
    exact D.old.head k v
  refine ⟨⟨D.start,D.result,fun _ _ _ _ h => h,?_,p,?_⟩,Nat.le_refl _,rfl,
    fun _ h => h,fun _ _ _ _ _ _ u _ => u,?_,?_⟩
  · intro x l e
    rcases Nat.eq_or_lt_of_le l with rfl|k
    · have h := D.source.kind;rw [e.kind] at h;contradiction
    exact D.old.col k e
  · intro x l e
    refine ⟨Nat.le_trans (owner_le _ _) l,?_⟩
    rcases Nat.eq_or_lt_of_le l with rfl|k
    · exact owner_equal D.target
    exact (D.old.own k).symm
  · intro x r y k _ l v
    exact ⟨Nat.le_trans (v.index D.start.1.toForm) k,D.ray l v⟩
  intro x k e l
  apply (D.previous e l).limit D.start.1.toForm
  exact fun _ _ r _ s => ⟨Nat.le_trans r k,s⟩

end Replaced

end BLBMS
