import Bound.Select
/-! Primitive applications in the term language. The guard on
subevaluation ensures that its stage is strictly earlier. -/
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

def Singular (U : Obj D → Obj D → Prop) :=
  ∀ ⦃x y z⦄, U x y → U x z → y=z

structure Engine (W : Scope D) where
  request : Obj D → Obj D → Obj D → Prop
  allowed : Controlled W request
  pure : Obj D → Obj D → Prop
  check : ∀ {X : Type} {τ : Input D X} {u v : X → Obj D},
    Numerical W → Refers W τ u → Refers W τ v →
      Testable W τ (fun x => pure (u x) (v x))
  single : Singular pure

def Subrun (Δ : Oracle D) (b s x : Obj D) :=
  ∃ a, before a s ∧ ∃ p, before p s ∧ ∃ i, before i s ∧ Triple s a p i ∧
    Admits a ∧ mem a b ∧ Admits p ∧ mem p a ∧ before i p ∧ Run Δ a p i x

def LaterTest (Δ : Oracle D) (b s x : Obj D) :=
  ∃ a, before a s ∧ ∃ q, before q s ∧ s=pair a q ∧ x=s ∧
    mem a b ∧ before q a ∧ Δ a (tag D 2) q

def Engine.op (E : Engine W) (Δ : Oracle D) (b s x : Obj D) :=
  WithArg E.pure 0 s x ∨ WithArg (Subrun Δ b) 1 s x ∨
    WithArg (LaterTest Δ b) 2 s x ∨ WithArg (Pick E.request Δ b) 3 s x

theorem subrun_iff : Subrun Δ b (pair a (pair p i)) x ↔
    Admits a ∧ mem a b ∧ Admits p ∧ mem p a ∧ before i p ∧ Run Δ a p i x := by
  constructor
  · rintro ⟨_,_,_,_,_,_,v,h⟩
    obtain ⟨rfl,t⟩ := pair_injective (triple_iff.mp v)
    obtain ⟨rfl,rfl⟩ := pair_injective t
    exact h
  exact fun h => ⟨_,(before_pair _ _).1,_,Obj.trans (before_pair _ _).1 (before_pair _ _).2,
    _,Obj.trans (before_pair _ _).2 (before_pair _ _).2,triple_iff.mpr rfl,h⟩

theorem later_iff : LaterTest Δ b (pair a q) x ↔
    x=pair a q ∧ mem a b ∧ before q a ∧ Δ a (tag D 2) q := by
  constructor
  · rintro ⟨_,_,_,_,v,h⟩
    obtain ⟨rfl,rfl⟩ := pair_injective v
    exact h
  exact fun h => ⟨_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,h⟩

theorem subrun_test (d : Numerical W) (s : Platform W τ δ)
    (r : Refers W τ w) (p : Refers W τ u) (q : Refers W τ v) :
    Testable W τ (fun x => Subrun (δ x) (w x) (u x) (v x)) := by
  unfold Subrun; repeat' calc_step

theorem later_test (d : Numerical W) (s : Platform W τ δ)
    (r : Refers W τ w) (p : Refers W τ u) (q : Refers W τ v) :
    Testable W τ (fun x => LaterTest (δ x) (w x) (u x) (v x)) := by
  unfold LaterTest; repeat' calc_step

omit [OrderedBasis D] in
theorem on_stage (o : Ordinal c) (l : mem b c ∨ b=c) (m : mem a b) : mem a c :=
  l.elim (fun j => o.1 _ j _ m) (fun j => j ▸ m)

def PriorUnique (Δ : Oracle D) (b : Obj D) :=
  ∀ ⦃a p i x y⦄, Admits a → mem a b → Admits p → mem p a → before i p →
    Run Δ a p i x → Run Δ a p i y → x=y

theorem Subrun.unique (m : PriorUnique Δ b) (u : Subrun Δ b z x) (v : Subrun Δ b z y) : x=y := by
  obtain ⟨a,_,p,_,i,_,e,t,l,f,n,k,h⟩ := u
  rw [triple_iff.mp e,subrun_iff] at v
  exact m t l f n k h v.2.2.2.2.2

theorem Subrun.up (h : Subrun Δ b z x) (o : Ordinal c) (l : mem b c ∨ b=c)
    (e : Across Δ Θ b) : Subrun Θ c z x := by
  obtain ⟨a,_,p,_,i,_,t,v,m,w,j,d,k⟩ := h
  rw [triple_iff.mp t,subrun_iff]
  exact ⟨v,on_stage o l m,w,j,d,(e.run m).mp k⟩

theorem LaterTest.up (h : LaterTest Δ b z x) (o : Ordinal c) (l : mem b c ∨ b=c)
    (e : Across Δ Θ b) : LaterTest Θ c z x := by
  obtain ⟨a,_,q,_,rfl,rfl,m,k,v⟩ := h
  exact later_iff.mpr ⟨rfl,on_stage o l m,k,(e _ m 2 _ k).mp v⟩

namespace Engine
variable (E : Engine W)

theorem op_test (d : Numerical W) (s : Platform W τ δ)
    (r : Refers W τ w) (p : Refers W τ u) (q : Refers W τ v) :
    Testable W τ (fun x => E.op (δ x) (w x) (u x) (v x)) := by
  unfold op WithArg
  repeat' first | apply E.check d | apply subrun_test d | apply later_test d |
    apply pick_test E.allowed d | calc_step

theorem op0 : E.op Δ b (Node 0 z) x ↔ E.pure z x := by
  simp [op,withArg_iff]

theorem op1 : E.op Δ b (Node 1 z) x ↔ Subrun Δ b z x := by
  simp [op,withArg_iff]

theorem op2 : E.op Δ b (Node 2 z) x ↔ LaterTest Δ b z x := by
  simp [op,withArg_iff]

theorem op3 : E.op Δ b (Node 3 z) x ↔ Pick E.request Δ b z x := by
  simp [op,withArg_iff]

theorem op_single (m : PriorUnique Δ b) : Singular (E.op Δ b) := by
  rintro _ x y (⟨z,_,rfl,h⟩|⟨z,_,rfl,h⟩|⟨z,_,rfl,h⟩|⟨z,_,rfl,h⟩) k
  · exact E.single h ((E.op0).mp k)
  · exact h.unique m ((E.op1).mp k)
  · obtain ⟨_,_,_,_,_,r,_⟩ := h
    obtain ⟨_,_,_,_,_,s,_⟩ := (E.op2).mp k
    exact r.trans s.symm
  exact h.unique ((E.op3).mp k)

theorem op_up (m : Admits b) (o : Ordinal c) (l : mem b c ∨ b=c)
    (e : Across Δ Θ b) (h : E.op Δ b z x) : E.op Θ c z x := by
  rcases h with ⟨_,_,rfl,h⟩|⟨_,_,rfl,h⟩|⟨_,_,rfl,h⟩|⟨_,_,rfl,h⟩
  · exact E.op0.mpr h
  · exact E.op1.mpr (h.up o l e)
  · exact E.op2.mpr (h.up o l e)
  exact E.op3.mpr (h.up m o l e)
end Engine
end GapStudy.ThreeSort.Local.Obj.BLBMS
