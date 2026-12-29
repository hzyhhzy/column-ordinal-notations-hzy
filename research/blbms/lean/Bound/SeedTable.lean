import Bound.SeedLegal
/-! Extend a recorded assignment by one strictly larger value. -/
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

variable {P H I : Obj D → Prop} {T₀ : Obj D → Obj D → Prop}
variable {C : Play W}
variable {Y : Type} {υ : Input D Y} {π : Y → X} {σ : Y → Obj D}
    {ξ η ζ : X → M.N} {P₀ : X → M.N → Prop}
variable {t₀ : History.TrueArithmetic M}
open OneY.PairPTO.ACA (lessIndex)
open Arith (World genuine)

open _root_.BLBMS.Numeric
set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {P₁ P₂ H₁ H₂ e₁ e₂ e₃ r₁ r₂ i₁ i₂ j₁ j₂ n₁ n₂ d₁ d₂ : M.N}
    {ξ₁ ξ₂ ξ₃ ξ₄ ξ₅ : X → M.N}
variable {O O' O₁ O₂ O₃ : M.N → Obj D}

local notation "𝔸" => world D t₀

variable {f₁ f₂ i₃ i₄ j₃ j₄ k₁ k₂ k₃ m₁ m₂ : M.N}


theorem Ranked.next_below (r : Ranked t₀ P₁ O) (e : EndsAt t₀ P₁ O a)
    (v : Admits b) (u : mem a b) (l : live 𝔸 P₁ e₁) : mem (O e₁) b :=
  (r.upto e l).elim (fun m => v.ord.1 _ u _ m) fun h => h.symm ▸ u

theorem Ranked.grow (r : Ranked t₀ P₁ O) (e : EndsAt t₀ P₁ O a)
    (v : Admits b) (u : mem a b) (j : previous 𝔸 P₂ P₁ e₁) (E : EndsAt t₀ P₂ O b) :
    Ranked t₀ P₂ O := by
  obtain ⟨d,t⟩ := previousRead 𝔸 j
  have s := (readOk 𝔸 d).1
  refine ⟨s,?_,?_⟩
  · intro i l
    rcases lastCases 𝔸 s t l with rfl|k
    · rw [E _ t]; exact v
    exact r.admissibleAt ((previousLive 𝔸 j).mpr ⟨l,k⟩)
  intro i l y p h
  have k := beforeLast s l p h
  have q := (previousLive 𝔸 j).mpr ⟨l,toLast s l k t⟩
  rcases lastCases 𝔸 s t p with rfl|g
  · rw [E _ t]; exact r.next_below e v u q
  have z := (previousLive 𝔸 j).mpr ⟨p,g⟩
  exact r.ascend q z ((readOrder 𝔸 d q z).mp h)

namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem growTable (m : UpTo b z) (v : Admits b) (a' : Admits a) (u : mem a b)
    (g' : Grade t₀ (Ask g) 3 P₁ a O) (j : previous 𝔸 P₂ P₁ e₁) :
    ∃ h, before h b ∧ Agrees t₀ P₁ O (label t₀ P₂ b h) := by
  have n : UpTo a z := .inl (m.lower R₀.ordinal u)
  have w := R₀.reach n
  obtain ⟨h,l,f,i⟩ := g'
  let U := label t₀ P₁ a h
  let S := fun j y => live 𝔸 P₁ j ∧ U j=y
  have p : LocalTable W S := by
    intro X τ a b m k
    exact (live_local (t₀:=t₀) R₀.numbers P₁ m).and
      (label_local (t₀:=t₀) R₀.numbers w (Scope.lower w l) P₁ m k)
  have c : PartialFn S := fun _ _ _ l m => l.2.symm.trans m.2
  have s := R₀.ranked n a' (f.grade t₀)
  obtain ⟨q,k⟩ := key_bound 𝔸 s.1
  obtain ⟨y,t,G'⟩ := make_table R₀.numbers (R₀.reach m) v p c
    (fun _ _ r => r.2 ▸ Obj.earlier (s.next_below (label_end _ _ _ _) v u r.1))
    ⟨q,fun j _ m => k j m.1⟩
  refine ⟨y,t,i.trans ?_⟩
  intro e g₁
  obtain ⟨d,a⟩ := previousRead 𝔸 j
  have l' := (readOk 𝔸 d).1
  obtain ⟨x,g₂⟩ := (previousLive 𝔸 j).mp g₁
  have r := beforeLast l' x (last_live 𝔸 _ _ l' a) g₂
  exact (Stored.read (h:=y) (b:=b) (x:=U e) ⟨r,G'.lookup c ⟨g₁,rfl⟩⟩).symm
end Room

#print axioms Ranked.grow
#print axioms Room.growTable
end GapStudy.ThreeSort.Local.Obj.BLBMS
