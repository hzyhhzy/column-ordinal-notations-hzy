import Bound.Testable
namespace GapStudy.ThreeSort.Local.Obj.BLBMS
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A B K : Space D} {a b c x y z t μ : Obj D} {f : Obj D → Obj D}
    {X : Type} {τ : Input D X} {P Q : X → Prop}
    {u v w : X → Obj D} {R : X → Obj D → Prop}

theorem Refers.part (d : Bool) (p : Refers W τ u) (q : Refers W τ v) :
    Testable W τ (fun x => Part d (u x) (v x)) := by
  cases d
  · exact p.mem q
  exact p.before q

theorem Testable.some (d : Bool) (h : Refers W τ u)
    (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => ∃ y, Part d y (u x) ∧ R x y) := by
  refine ⟨Plain.some d h.mark p.plain,?_⟩
  intro A μ s k
  let F (x : X) y := Part d y (u x) ∧ R x y
  have J := ((Refers.snd W τ).part d h.fst).and p
  have G := k.reflect (P:=F) s J.plain
  refine (G.and s (J.demand s (k.up s))).weaken ?_
  rintro t _ _ ⟨l,n⟩ B f C b x y e
  obtain ⟨g,r⟩ := h.link b e
  constructor
  · rintro ⟨z,j,m⟩
    have L := (C.inside g).before (part_prior j)
    obtain ⟨w,v,Q⟩ := l x e.dom ⟨_,(mem_level _ _).mpr L,j,m⟩
    exact ⟨_,(n C b (e.bind v)).mp Q⟩
  rintro ⟨z,j,m⟩
  have V : Inside B (u y) := r ▸ C.iso.image _ ⟨g,C.inside g⟩
  obtain ⟨w,v,rfl⟩ := C.iso.onto z (V.before (part_prior j))
  exact ⟨_,(n C b (e.bind v.1)).mpr ⟨j,m⟩⟩

theorem Testable.each (d : Bool) (h : Refers W τ u)
    (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => ∀ y, Part d y (u x) → R x y) :=
  (Testable.some (R:=fun x y => ¬R x y) d h p.neg).neg.congr fun _ => by simp

theorem Testable.exMem (h : Refers W τ u)
    (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => ∃ y, mem y (u x) ∧ R x y) :=
  Testable.some false h p

theorem Testable.exPrior (h : Refers W τ u)
    (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => ∃ y, before y (u x) ∧ R x y) :=
  Testable.some true h p

theorem Testable.allMem (h : Refers W τ u)
    (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => ∀ y, mem y (u x) → R x y) :=
  Testable.each false h p

theorem Testable.allPrior (h : Refers W τ u)
    (p : Testable W (extra τ) (fun w => R w.1 w.2)) :
    Testable W τ (fun x => ∀ y, before y (u x) → R x y) :=
  Testable.each true h p

theorem Refers.double (a : Refers W τ u) (b : Refers W τ v) (c : Refers W τ w) :
    Testable W τ (fun x => Double (u x) (v x) (w x)) := by
  refine ((b.mem a).and ((c.mem a).and (Testable.allMem
    (R:=fun x z => z=v x ∨ z=w x) a (((Refers.snd W τ).eq b.fst).or
      ((Refers.snd W τ).eq c.fst))))).congr ?_
  intro x
  exact ⟨fun h z => ⟨h.2.2 z,fun e => e.elim (fun l => l.symm ▸ h.1) (fun l => l.symm ▸ h.2.1)⟩,
    fun h => ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),fun z => (h z).mp⟩⟩

theorem Refers.pair (a : Refers W τ u) (b : Refers W τ v) (c : Refers W τ w) :
    Testable W τ (fun x => u x = Obj.pair (v x) (w x)) := by
  have g := Refers.snd W τ
  have j := Refers.snd W (extra τ)
  let F (x : X) l r := Double l (v x) (v x) ∧ Double r (v x) (w x) ∧ Double (u x) l r
  have T := Testable.exMem (R:=fun x l => ∃ r, Obj.mem r (u x) ∧ F x l r) a
    (Testable.exMem (R:=fun d r => F d.1 d.2 r) a.fst
      ((g.fst.double b.fst.fst b.fst.fst).and
        ((j.double b.fst.fst c.fst.fst).and (a.fst.fst.double g.fst j))))
  refine T.congr ?_
  intro x
  rw [← pair_iff]
  refine ⟨?_,?_⟩
  · rintro ⟨l,_,r,_,h⟩
    exact ⟨l,r,h⟩
  rintro ⟨l,r,k,m,p⟩
  exact ⟨l,(p _).mpr (.inl rfl),r,(p _).mpr (.inr rfl),k,m,p⟩

theorem Refers.entry (a : Refers W τ u) (b : Refers W τ v) (c : Refers W τ w) :
    Testable W τ (fun x => At (u x) (v x) (w x)) := by
  refine (Testable.exMem (R:=fun x z => z=Obj.pair (v x) (w x)) a
    ((Refers.snd W τ).pair b.fst c.fst)).congr ?_
  intro x; simp [At]

end GapStudy.ThreeSort.Local.Obj.BLBMS
