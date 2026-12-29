import Compare.Address
/-! Transport every selected tree, by induction on the amount of source graph left to read. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {h k r t x y z i j u v : Nat} {f g : Nat → Nat}
  {K L : Nat → Prop} {R : Rel}

variable {n m w : Nat}

open BTBMS (Forest Column Tree)
variable {p d c : Nat} {H J : Forest} {Q U : Column} {X Y : List Column}


variable {σ : Nat → Nat}

namespace ReadBand
variable (D : ReadBand a b h k K f a.length g)
  (sub : ∀ ⦃i K g k H⦄, h<i → Bundle a b i k K g → Acts a b (owner a i) K g σ →
    BodyPick a i H → BodyPick b k (Tree.map σ H))
include D sub

theorem takeHeads (V : Subrow a h t) (F : Acts a b t (FullChart a h K) g σ)
    (J : FullChart a h K j) (P : PickHeads a t j Q) :
    PickHeads b (g t) (g j) (Tree.mapCol σ Q) := by
  have s := D.left.1.toForm
  induction Q generalizing j with
  | nil => exact .nil
  | cons i Q ih =>
    obtain ⟨r,X⟩ := i
    obtain ⟨x,E,l,d,w,o⟩ := P.first
    have A := V.face.direct V.col s E
    exact .cons (D.rows.mem A.onChart V.col E) (D.rows.strict J A.onChart l)
      (D.translates V.face V.col F E d)
      (sub A.1.1 (D.open_body A (V.col.head E)) (subActs E F) w)
      (ih A.onChart o)

theorem takeCols (V : Subrow a h t) (F : Acts a b t (FullChart a h K) g σ)
    (P : PickCols a ((cell a h).depth+1) t X) :
    PickCols b ((cell b k).depth+1) (g t) (Tree.mapCols σ X) := by
  have s := D.left.1.toForm
  have S := D.right.1.toForm
  induction X generalizing t with
  | nil => exact .nil
  | cons Q X ih =>
    obtain ⟨_,_,p,q⟩ := P.first
    have B := D.basis.subrow s S V
    refine .cons B.col B.depth (D.takeHeads sub V F V.face.onChart p) ?_
    cases X with
    | nil => exact .nil
    | cons u z =>
      have W := V.next q.first.1 q.first.2.1
      rw [←D.basis.next_row s S V W]
      exact ih W (D.nextActs V W F) q

end ReadBand

theorem Bundle.read {h k : Nat} {K : Nat → Prop} {f : Nat → Nat} {H : Forest} (D : Bundle a b h k K f) (F : Acts a b (owner a h) K f σ)
    (P : BodyPick a h H) : BodyPick b k (Tree.map σ H) := by
  obtain ⟨g,E⟩ := D.fill a.length
  have sub : ∀ ⦃i K g k H⦄, h<i → Bundle a b i k K g → Acts a b (owner a i) K g σ →
      BodyPick a i H → BodyPick b k (Tree.map σ H) := by
    intro i L u v Y l A B C
    have n := A.block.choose_spec.left.bound
    exact Bundle.read A B C
  unfold BodyPick at P ⊢
  rw [map_cols]
  cases e : Tree.cols H with
  | nil => exact .nil
  | cons Q X =>
    rw [e] at P
    have Y := P.first
    have z := E.basis.left
    have l : Within a h (h+1) := by
      refine ⟨Nat.lt_succ_self _,(past_spec (Nat.lt_succ_self h) Y.1.bound).mpr ?_⟩
      intro i p q
      rw [show i=h+1 by omega,Y.2.1];omega
    have V := Subrow.make z l Y.2.1
    rw [←E.basis.first_row D.left.1.toForm D.right.1.toForm V]
    exact E.takeCols sub V (E.firstActs V F) P
termination_by a.length-h
decreasing_by omega

#print axioms Bundle.read
end BLBMS
