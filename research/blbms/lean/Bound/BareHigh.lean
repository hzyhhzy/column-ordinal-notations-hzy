import Bound.BareGuard
/-! Closure of the lower test under full moves, including a post at the terminal head. -/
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

variable {B₁ B₂ Z₀ : Obj D → Obj D → Prop} {A₁ A₂ : M.N → Obj D → Prop}
    {B₀ : M.N → Prop}


namespace Room
variable (R₀ : Room W t₀ G g z)
include R₀

theorem lowStep (m : UpTo b z) (a : Admits b) (s : bare 𝔸 P₁ i₁)
    (r : Grade t₀ (Ask g) 1 P₁ b O)
    (v : Substitute t₀ (Ask g) P₁ P₂ O O') (u : Storable t₀ P₂ b O') :
    Grade t₀ (Ask g) 1 P₂ b O' := by
  obtain ⟨h,_,f,l⟩ := r
  obtain ⟨k,w,e⟩ := u
  obtain ⟨q,d,p,t,y,c⟩ := v.congr l e
  have C := (fitOk 𝔸 t).1
  have R := R₀.current m a (.inl rfl) (bare_enough C s) f
  have B := fitBare 𝔸 t s
  by_cases z : post 𝔸 d ∧ last 𝔸 P₁ (slotE 𝔸 (pivot 𝔸 d))
  · have v := (c.resolve_right (fun h => h.1 z.1)).2
    rw [←fitTerminal t s z.1 z.2,show atLabel t₀ (label t₀ P₁ b h) (pivot 𝔸 d) = b
      from label_last z.2] at v
    exact v.congr e.symm
  have j := (window_view g b 1).symm
  have n := j.available t R.1.1 (label_end _ _ _ _) (by decide)
    (fun i u => (z ⟨i,u⟩).elim) c
  have I := j.legal (bare_enough q.1.1 B) (label_end _ _ _ _) q
  obtain ⟨l,h'⟩ := registered_iff.mp f
  have u := board_low a w P₂
  have v := ((R₀.ask m l (.inl rfl)).mp h').step a
    (trial_iff.mpr ⟨I,d,p,t,y,n⟩) u
  exact ⟨k,w,registered_iff.mpr ⟨u,(R₀.ask m u (.inl rfl)).mpr v⟩,e⟩

theorem bareHigh (m : UpTo b z) (a : Admits b) (s : bare 𝔸 P₁ i₁)
    (r : Grade t₀ (Ask g) 1 P₁ b O) : Grade t₀ (Ask g) 3 P₁ b O := by
  obtain ⟨h,l,f,u⟩ := r
  refine ⟨h,l,?_,u⟩
  refine R₀.invariant m a
    (bareWith_local R₀.numbers R₀.table (R₀.reach m) 1) ?_ ?_ l ⟨⟨_,s⟩,f.grade _⟩
  · rintro i k w ⟨⟨j,t⟩,r⟩
    obtain ⟨v,_,q,e⟩ := r
    have S : ok 𝔸 i := by
      obtain ⟨m',f'⟩ := registered_iff.mp q
      exact (obligation_iff.mp (((R₀.ask m m' (.inl rfl)).mp f').now a)).1.1.1
    exact R₀.valid m a (.inl rfl) (bare_enough S t) ⟨v,by
      exact Obj.trans (tail_low _ _) (registered_iff.mp q).1,q,e⟩
  rintro i k j v _ w ⟨⟨x,t⟩,r⟩ f
  obtain ⟨_,d,_,e,_,_⟩ := id f
  exact ⟨⟨_,fitBare 𝔸 e t⟩,R₀.lowStep m a t r f ⟨v,w,Agrees.refl _ _ _⟩⟩
end Room

#print axioms Room.lowStep
#print axioms Room.bareHigh
end GapStudy.ThreeSort.Local.Obj.BLBMS
