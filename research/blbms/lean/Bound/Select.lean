import Bound.Platform
/-! The search primitive for supplies. On success the output is the
first pair of an earlier endpoint and a qualifying table item. -/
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

def Across (Δ Θ : Oracle D) (b : Obj D) :=
  ∀ a, mem a b → ∀ n : ℕ, ∀ x, before x a → (Δ a (tag D n) x ↔ Θ a (tag D n) x)

theorem across_window (g b i : Obj D) : Across (Window g b i) (Ask g) b :=
  fun _ m n _ e => and_iff_right ⟨.inl m,tag_mem _ n⟩ |>.trans (and_iff_right e)

theorem Across.run (e : Across Δ Θ b) (l : mem a b) :
    Run Δ a p i x ↔ Run Θ a p i x := by
  rw [run_iff,run_iff]
  exact and_congr_right (e a l 0 _)

theorem Across.symm (e : Across Δ Θ b) : Across Θ Δ b :=
  fun _ m n _ l => (e _ m n _ l).symm

theorem Across.thenAcross (e : Across Δ Θ b) (s : Across Θ Λ b) : Across Δ Λ b :=
  fun _ m n _ l => (e _ m n _ l).trans (s _ m n _ l)

theorem Across.down (e : Across Δ Θ b) (o : Ordinal b) (l : mem a b) : Across Δ Θ a :=
  fun _ m => e _ (o.1 _ l _ m)

def Offer (F : Obj D → Obj D → Obj D → Prop) (Δ : Oracle D) (b q w : Obj D) :=
  ∃ a, before a w ∧ ∃ z, before z w ∧ w=pair a z ∧
    Admits a ∧ mem a b ∧ before z a ∧ Δ a (tag D 3) z ∧ F q a z

def Pick (F : Obj D → Obj D → Obj D → Prop) (Δ : Oracle D) (b q w : Obj D) :=
  Offer F Δ b q w ∧ ∀ z, before z w → ¬ Offer F Δ b q z

def Controlled (W : Scope D) (F : Obj D → Obj D → Obj D → Prop) :=
  ∀ {X : Type} {τ : Input D X} {u v w : X → Obj D}, Numerical W →
    Refers W τ u → Refers W τ v → Refers W τ w →
      Testable W τ (fun x => F (u x) (v x) (w x))

theorem offer_test (h : Controlled W F) (d : Numerical W) (e : Platform W τ δ)
    (s : Refers W τ u) (q : Refers W τ v) (z : Refers W τ w) :
    Testable W τ (fun x => Offer F (δ x) (u x) (v x) (w x)) := by
  unfold Offer
  repeat' first | apply h d | calc_step

theorem pick_test (h : Controlled W F) (d : Numerical W) (e : Platform W τ δ)
    (s : Refers W τ u) (q : Refers W τ v) (z : Refers W τ w) :
    Testable W τ (fun x => Pick F (δ x) (u x) (v x) (w x)) := by
  unfold Pick
  repeat' first | apply offer_test h d | calc_step

theorem offer_iff : Offer F Δ b q (pair a z) ↔
    Admits a ∧ mem a b ∧ before z a ∧ Δ a (tag D 3) z ∧ F q a z := by
  constructor
  · rintro ⟨_,_,_,_,e,m⟩
    obtain ⟨rfl,rfl⟩ := pair_injective e
    exact m
  exact fun h => ⟨_,(before_pair _ _).1,_,(before_pair _ _).2,rfl,h⟩

theorem Offer.low (h : Offer F Δ b q x) (t : Admits b) : before x b := by
  obtain ⟨a,_,z,_,rfl,_,m,k,_⟩ := h
  exact t.pack (earlier m) (Obj.trans k (earlier m))

theorem Pick.unique (h : Pick F Δ b q x) (k : Pick F Δ b q y) : x=y :=
  First.unique (P:=Offer F Δ b q) h k

theorem Offer.up (h : Offer F Δ b q x) (o : Ordinal c) (l : mem b c ∨ b=c)
    (e : Across Δ Θ b) : Offer F Θ c q x := by
  obtain ⟨a,_,z,_,rfl,v,m,k,w,s⟩ := h
  exact offer_iff.mpr ⟨v,l.elim (fun L => o.1 _ L _ m) (fun L => L ▸ m),k,
    (e _ m 3 _ k).mp w,s⟩

theorem Offer.down (h : Offer F Θ c q x) (o : Ordinal b) (m : before x b)
    (e : Across Δ Θ b) : Offer F Δ b q x := by
  obtain ⟨a,t,z,_,rfl,v,_,k,w,s⟩ := h
  have j := (ord_before v.ord o).mp (Obj.trans t m)
  exact offer_iff.mpr ⟨v,j,k,(e _ j 3 _ k).mpr w,s⟩

theorem Pick.up (h : Pick F Δ b q x) (m : Admits b) (o : Ordinal c)
    (l : mem b c ∨ b=c) (e : Across Δ Θ b) : Pick F Θ c q x :=
  ⟨h.1.up o l e,fun _ j w => h.2 _ j (w.down m.ord (Obj.trans j (h.1.low m)) e)⟩

theorem pick_exists (h : Controlled W F) (d : Numerical W) (l : W.has g) (v : W.has b)
    (f : W.has q) (E : Admits b) (j : Offer F (Ask g) b q x) :
    ∃ z, Pick F (Ask g) b q z := by
  obtain ⟨A,a,r⟩ := Scope.part_set (c:=true) v
  have k := plain4 (F:=fun g => Offer F (Ask g))
    (fun g v m n => offer_test h d (.full g) v m n) (Mark.const l)
    (Mark.const v) (Mark.const f) (Mark.id W)
  obtain ⟨t,_,w⟩ := k.fast.sep a
  obtain ⟨z,q,L⟩ := least t ⟨_,(w _).mpr ⟨(r _).mpr (j.low E),j⟩⟩
  exact ⟨z,((w _).mp q).2,fun y m n => L _ m ((w _).mpr ⟨(r _).mpr (n.low E),n⟩)⟩
end GapStudy.ThreeSort.Local.Obj.BLBMS
