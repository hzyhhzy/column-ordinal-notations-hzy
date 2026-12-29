import BLBMS.Missing
/-! The image of an earlier slot in a finished donor is never missing. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l v n : Nat}
variable {p q w : Frame} {e f g : Event}


variable {d c : Nat} {F : Nat → Nat}

theorem Relocate.partner_image (p : Relocate a b r l t d c F) (s : inScope a)
    (u : l ≤ x) (k : IsHead a x) (q : j ∈ heads a (BLBMS.owner a x)) :
    Port a r l j ∧ F j ∈ heads b (BLBMS.owner b (x+d)) := by
  rw [p.owner s u k]
  rcases p.source.owner s u k with h|h
  · rw [h] at q
    rw [h,p.start]
    refine ⟨?_,p.root_head q⟩
    rcases Nat.lt_or_ge j l with g|g
    · exact .inr (.inr (.inl ⟨q,g⟩))
    exact .inr (.inr (.inr g))
  have v := Nat.le_trans h (Nat.le_of_lt (head_mem q).1)
  rw [p.lateEq h,p.lateEq v]
  exact ⟨.inr (.inr (.inr v)),
    (p.heads h v (k.ownerCol s).bound (head_within q).bound).mpr q⟩

theorem Paste.covered (p : Paste a b r l t d c F) (s : Finished a)
    (u : l ≤ x) (k : IsHead a x) (q : Carried a b r t d x F)
    (m : Missing b (x+d) (F y)) (v : Port a r l y) (z : Slot a (parent a x) y) :
    False := by
  have e : Port a r l x := .inr (.inr (.inr u))
  have g := e.goal p.source s.toForm k
  have h := e.root p.source s.toForm k
  have r' := p.parent u k q.addr
  have w := m.lt
  rw [r',q.fixed] at w
  rcases slot_trichotomy (parent a x) y (dest a x) with L|L|L
  · obtain ⟨a',b',c'⟩ := s.bridge k z (Ray.direct s.toForm k) L
    obtain ⟨v',u'⟩ := p.partner_image s.scope u k a'
    have l' := p.strict v' e b'
    rw [p.lateEq u] at l'
    refine m.absent u' l' ?_
    rw [r']
    exact p.ray v' c'
  · exact w.ne (congrArg F L)
  exact w.asymm (p.lt_slot h g v (s.link k).target L)

theorem Paste.internal_covered (p : Paste a b r l t d c F) (s : Finished a)
    (u : l ≤ x) (k : IsHead a x) (q : Carried a b r t d x F)
    (m : Missing b (x+d) y) (h : l ≤ parent a x) : False := by
  have g := m.mem
  rw [p.parent u k q.addr,p.lateEq h] at g
  obtain ⟨j,w,v,rfl⟩ := p.late (Nat.le_trans (Nat.add_le_add_right h d)
    (Nat.le_of_lt (head_mem g).1)) (head_within g).bound
  have b' := (s.link k).target.col
  have t' := (p.heads h w b'.bound v).mp g
  rw [←p.lateEq w] at m
  exact p.covered s u k q m (.inr (.inr (.inr w))) ⟨b',.inr t'⟩

theorem Paste.external_covered (p : Paste a b r l t d c F) (s : Finished a)
    (u : l ≤ x) (k : IsHead a x) (q : Carried a b r t d x F)
    (m : Missing b (x+d) y) (h : parent a x < r) : False := by
  have L := m.early p.form
  have v := (root_address p.scope m.head.bound m.head.kind).1
  have w := m.slot p.form
  rw [p.parent u k q.addr,p.early h] at w v
  have o := (m.head.ownerCol p.scope).bound
  have H : t = owner b (x+d) ∨ t ∈ visible b (BLBMS.owner b (x+d)) := by
    rcases p.target.owner p.scope (Nat.add_le_add_right u d) m.head with e|e
    · exact .inl e.symm
    exact .inr (p.target.visible e o)
  have A := Nat.lt_of_lt_of_le h p.ahead
  have B := slot_old v H w L A
  have C : t ≤ owner b (x+d) := H.elim Nat.le_of_eq fun e =>
    Nat.le_of_lt (visible_mem.mp e).1
  have D := slot_old (visible_back v A C) p.view w B h
  have Z := p.old.symm.key.slot (Nat.lt_trans D p.source.beginLt) w
  have M : Missing b (x+d) (F y) := by rw [p.early D]; exact m
  exact p.covered s u k q M (.inl D) Z

#print axioms Paste.covered
#print axioms Paste.internal_covered
#print axioms Paste.external_covered
end BLBMS
