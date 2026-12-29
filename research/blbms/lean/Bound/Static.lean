import Bound.Subpoint
/-! The nonrecursive primitives for labels. A graph lookup is defined
only when there is exactly one entry at the indicated key. -/
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

variable {g h G i j k : Obj D} {L : Recipe W} {u₁ u₂ u₃ : X → Obj D}

variable {p q r u' v' : Obj D} {S T : Space D} {Δ Θ : Oracle D}

open Terms (tag tag_mem)
variable {a' b' p' q' i' j' x' y' z' : Obj D} {Λ : Oracle D} {u₄ u₅ u₆ : X → Obj D}

variable {δ : X → Oracle D} {m n : ℕ} {U : Obj D → Obj D → Prop}
variable {F : Obj D → Obj D → Obj D → Prop}
variable {E : Engine W} {V : Obj D → Obj D → Prop}


def Lookup (s i y : Obj D) := At s i y ∧ ∀ z, before z s → At s i z → z=y

def Insert (s t y : Obj D) := mem t y ∧ (∀ u, mem u s → mem u y) ∧
  ∀ u, mem u y → mem u s ∨ u=t

theorem insert_iff : Insert x y z ↔ z=adj x y := by
  constructor
  · rintro ⟨s,t,u⟩
    exact extensional fun i => (Iff.intro (u i)
      (fun m => m.elim (t i) fun e => e.symm ▸ s)).trans (mem_adj x y i).symm
  rintro rfl
  exact ⟨(mem_adj _ _ _).mpr (.inr rfl),fun _ v => (mem_adj _ _ _).mpr (.inl v),
    fun _ => (mem_adj _ _ _).mp⟩

theorem entry_low (m : At x i y) : before y x :=
  Obj.trans (before_pair _ _).2 (earlier m)

theorem Lookup.unique (m : Lookup x i y) (s : Lookup x i z) : y=z :=
  s.2 _ (entry_low m.1) m.1

def Static (t v : Obj D) :=
  ∃ x, before x t ∧ ∃ y, before y t ∧
    ((Triple t (tag D 0) x y ∧ v=x) ∨ (Triple t (tag D 1) x y ∧ v=y) ∨
    (Triple t (tag D 2) x y ∧ Lookup x y v) ∨ (Triple t (tag D 3) x y ∧ Insert x y v))

theorem step_iff : Static (Node n (pair x y)) z ↔
    (n=0 ∧ z=x) ∨ (n=1 ∧ z=y) ∨ (n=2 ∧ Lookup x y z) ∨ (n=3 ∧ z=adj x y) := by
  have E (k : ℕ) (p q : Obj D) :
      Triple (Node n (pair x y)) (tag D k) p q ↔ n=k ∧ x=p ∧ y=q := by
    rw [triple_iff,← show Node k (pair p q) = pair (tag D k) (pair p q) from rfl,node_eq]
    exact and_congr_right fun _ => ⟨pair_injective,by rintro ⟨rfl,rfl⟩; rfl⟩
  unfold Static
  simp only [E,insert_iff]
  constructor
  · rintro ⟨_,_,_,_,⟨⟨i,rfl,rfl⟩,v⟩|⟨⟨i,rfl,rfl⟩,v⟩|⟨⟨i,rfl,rfl⟩,v⟩|⟨⟨i,rfl,rfl⟩,v⟩⟩
    · exact .inl ⟨i,v⟩
    · exact .inr (.inl ⟨i,v⟩)
    · exact .inr (.inr (.inl ⟨i,v⟩))
    exact .inr (.inr (.inr ⟨i,v⟩))
  intro h
  refine ⟨x,Obj.trans (before_pair _ _).1 (node_low _ _),y,
    Obj.trans (before_pair _ _).2 (node_low _ _),?_⟩
  simpa using h

theorem as_node (v : Triple t (tag D n) x y) : t=Node n (pair x y) := triple_iff.mp v

theorem static_single : Singular (@Static _ D _) := by
  rintro _ x y ⟨s,_,t,_,⟨v,l⟩|⟨v,l⟩|⟨v,l⟩|⟨v,l⟩⟩ m <;>
    rw [as_node v] at m <;> simp [step_iff] at m
  · exact l.trans m.symm
  · exact l.trans m.symm
  · exact l.unique m
  exact (insert_iff.mp l).trans m.symm

theorem static_test (d : Numerical W) (p : Refers W τ u) (q : Refers W τ v) :
    Testable W τ (fun x => Static (u x) (v x)) := by
  unfold Static Lookup Insert
  repeat' first | apply triple_test | apply tag_test d | bounded_step

def machine (c : Controlled W F) : Engine W where
  request := F
  allowed := c
  pure := Static
  single := static_single
  check := static_test

def Equipped (E : Engine W) := ∀ ⦃s x⦄, Static s x → E.pure s x

theorem equipped (c : Controlled W F) : Equipped (machine c) := fun _ _ => id

end GapStudy.ThreeSort.Local.Obj.BLBMS
