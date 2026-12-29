import Bound.Certificates
/-! Slot zero of the registration. All its applications inspect only
earlier endpoints, irrespective of how higher slots are filled. -/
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

namespace Engine
variable (E : Engine W)
def Result (E : Engine W) (Δ : Oracle D) (b p i x : Obj D) :=
  Admits b ∧ Admits p ∧ mem p b ∧ Proves (E.op Δ b) p b i x

def SlotZero (E : Engine W) (Δ : Oracle D) (b z : Obj D) :=
  ∃ p, before p z ∧ ∃ i, before i z ∧ ∃ x, before x z ∧
    Triple z p i x ∧ E.Result Δ b p i x

theorem derive_test (d : Numerical W) (s : Platform W τ δ)
    (a : Refers W τ u) (l : Refers W τ v) (p : Refers W τ w)
    (r : Refers W τ u₁) (q : Refers W τ u₂) :
    Testable W τ (fun x => Derive (E.op (δ x) (u x)) (v x) (w x) (u₁ x) (u₂ x)) := by
  unfold Derive WithArg AppVal MergeVal
  repeat' first | apply E.op_test d | calc_step

theorem proves_test (d : Numerical W) (s : Platform W τ δ)
    (a : Refers W τ u) (l : Refers W τ v) (p : Refers W τ w) (r : Refers W τ u₁) :
    Testable W τ (fun x => Proves (E.op (δ x) (u x)) (v x) (u x) (w x) (u₁ x)) := by
  unfold Proves Checked
  repeat' first | apply E.derive_test d | calc_step

theorem zero_test (d : Numerical W) (s : Platform W τ δ)
    (a : Refers W τ u) (l : Refers W τ v) :
    Testable W τ (fun x => E.SlotZero (δ x) (u x) (v x)) := by
  unfold SlotZero Result
  repeat' first | apply E.proves_test d | calc_step

theorem zero_iff : E.SlotZero Δ b (pair p (pair i x)) ↔ E.Result Δ b p i x := by
  constructor
  · rintro ⟨_,_,_,_,_,_,H,e⟩
    obtain ⟨rfl,M⟩ := pair_injective (triple_iff.mp H)
    obtain ⟨rfl,rfl⟩ := pair_injective M
    exact e
  exact fun h => ⟨_,(before_pair _ _).1,_,Obj.trans (before_pair _ _).1 (before_pair _ _).2,
    _,Obj.trans (before_pair _ _).2 (before_pair _ _).2,triple_iff.mpr rfl,h⟩

end Engine

theorem Engine.Result.pack (m : E.Result Δ b p i x) : before (pair p (pair i x)) b :=
  m.1.pack (earlier m.2.2.1) (m.1.pack
    (Obj.trans m.2.2.2.guards.1 (earlier m.2.2.1)) m.2.2.2.guards.2)

theorem Engine.Result.up (v : E.Result Δ b p i x) (o : Admits c)
    (l : mem b c ∨ b=c) (k : Across Δ Θ b) : E.Result Θ c p i x :=
  ⟨o,v.2.1,on_stage o.ord l v.2.2.1,v.2.2.2.up (l.imp_left earlier)
    fun _ _ => E.op_up v.1 o.ord l k⟩

theorem Engine.Result.change (v : E.Result Δ b p i x) (k : Across Δ Θ b) : E.Result Θ b p i x :=
  v.up v.1 (.inr rfl) k

def Implements (L : Recipe W) (E : Engine W) :=
  ∀ G Δ b z, L.run G Δ b (tag D 0) z ↔ E.SlotZero Δ b z

theorem Implements.evaluates (e : Implements L E) (r : L.Records G z g) (m : mem b z ∨ b=z) :
    Run (Ask g) b p i x ↔ E.Result (Ask g) b p i x := by
  have H := r.read m (tag D 0) (tag_mem _ _) (pair p (pair i x))
  have K := across_window g b (tag D 0)
  rw [run_iff]
  constructor
  · rintro ⟨s,q⟩
    exact (Engine.zero_iff E |>.mp ((e _ _ _ _).mp ((H s).mp q))).change K
  intro v
  exact ⟨v.pack,(H v.pack).mpr ((e _ _ _ _).mpr (E.zero_iff.mpr (v.change K.symm)))⟩

theorem Implements.persists (e : Implements L E) (G : Obj D) : PersistentRun L G := by
  intro g z _ _ O R a b p i x _ B _ _ _ l m h
  have f := (e.evaluates R (.inl (on_stage O m l))).mp h
  exact (e.evaluates R m).mpr (f.up B (.inl l) (fun _ _ _ _ _ => Iff.rfl))
#print axioms Implements.persists
end GapStudy.ThreeSort.Local.Obj.BLBMS
