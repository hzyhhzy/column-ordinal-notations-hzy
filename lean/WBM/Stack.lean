import Control
import Passive

/-! The three orders are used in different positions. A subtree of live
    columns is ordered by the stack relation. At unchanged stack use the
    whole projected parent matrix. Then take the highest changed colour. -/
namespace Columns
open WBM.Control

inductive Pop : List Word → List Word → Prop
  | replace {head tail kids} (each : ∀ b ∈ kids, Child b head) :
      Pop (kids ++ tail) (head :: tail)

theorem push_one {h : Word} (a : Acc Child h) :
    ∀ rest, Acc Pop rest → Acc Pop (h::rest) := by
  induction a with
  | intro h _ ih =>
    intro rest tail
    constructor
    intro s cut
    cases cut with
    | @replace _ _ kids each =>
      induction kids with
      | nil => exact tail
      | cons c kids smaller =>
        rw [List.cons_append]
        exact ih c (each c (by simp)) _ (smaller (fun w e => each w (by simp [e])))

def Ready (s : List Word) := ∀ w ∈ s, Acc Child w
theorem Ready.good {s} (h : Ready s) : Acc Pop s := by
  induction s with
  | nil =>
    constructor
    intro _ e; cases e
  | cons w s ih => exact push_one (h _ (by simp)) _ (ih (fun u e => h u (by simp [e])))

structure Layer where
  live : List Word
  flat : Board

def Prepared (a : Layer) := Ready a.live ∧ Bounded a.flat.width a.flat.edges
def Down (b a : Layer) :=
  Prepared b ∧ (Pop b.live a.live ∨ b.live=a.live ∧ Passive b.flat a.flat)

theorem layer_accessible (a : Layer) (r : Acc Pop a.live) (s : Acc Passive a.flat) :
    Acc Down a := by
  cases a with
  | mk live flat =>
    change Acc Pop live at r
    change Acc Passive flat at s
    induction r generalizing flat with
    | intro live _ ih =>
      induction s with
      | intro flat _ jh =>
        constructor
        rintro ⟨v,m⟩ ⟨⟨_,bound⟩,move⟩
        change Pop v live ∨ v=live ∧ Passive m flat at move
        rcases move with cut | ⟨rfl,cut⟩
        · exact ih _ cut m (passive_accessible m bound)
        · exact jh m cut

theorem Prepared.accessible {a : Layer} (p : Prepared a) : Acc Down a :=
  layer_accessible a p.1.good (passive_accessible _ p.2)

/-- height 0 uses only width. Colour k+1 uses the active and passive
    statistics, and may reset any of the lower colours. -/
structure Profile (σ : Type) where
  width : σ → Nat
  view : Nat → σ → Layer

namespace Profile
variable {σ : Type} (P : Profile σ) (Step : σ → σ → Prop)

def Healthy (a : σ) := ∀ d, Prepared (P.view d a)

def Descent : Nat → σ → σ → Prop
  | 0,b,a => P.width b < P.width a
  | n+1,b,a => Down (P.view (n+1) b) (P.view (n+1) a) ∨
      P.view (n+1) b=P.view (n+1) a ∧ Descent n b a

theorem focus {d n a b} (dn : d≤n)
    (high : ∀ i, d<i → P.view i b=P.view i a)
    (zero : d=0 → P.width b<P.width a)
    (pos : 0<d → Down (P.view d b) (P.view d a)) :
    P.Descent n b a := by
  induction n with
  | zero => exact zero (by omega)
  | succ n ih =>
    rw [Descent]
    by_cases e : d=n+1
    · rw [← e]
      exact .inl (pos (by omega))
    · exact .inr ⟨high _ (by omega),ih (by omega)⟩

def Restricted (n : Nat) (b a : σ) := Step b a ∧ P.Descent n b a

theorem liftAcc (n : Nat) {a : σ} (small : Acc (P.Restricted Step n) a)
    {l : Layer} (eq : P.view (n+1) a = l)
    (next : ∀ b : σ, Down (P.view (n+1) b) l → P.Healthy b →
      Acc (P.Restricted Step (n+1)) b)
    (ok : P.Healthy a) (preserves : ∀ b c, Step b c → P.Healthy c → P.Healthy b) :
    Acc (P.Restricted Step (n+1)) a := by
  induction small with
  | intro a _ ih =>
    constructor
    rintro b ⟨move,low⟩
    have v := preserves b a move ok
    rw [Descent] at low
    rcases low with head | ⟨same,cut⟩
    · exact next b (eq ▸ head) v
    · exact ih b ⟨move,cut⟩ (same.trans eq) v

theorem acc (n : Nat) (preserves : ∀ b c, Step b c → P.Healthy c → P.Healthy b) :
    ∀ a, P.Healthy a → Acc (P.Restricted Step n) a := by
  induction n with
  | zero =>
    intro a _
    suffices ∀ t, Acc Nat.lt t → ∀ a, P.width a=t → Acc (P.Restricted Step 0) a from
      this _ (Nat.lt_wfRel.wf.apply _) a rfl
    intro t good
    induction good with
    | intro t _ ih =>
      intro a e
      constructor
      rintro b ⟨_,h⟩
      change P.width b < P.width a at h
      exact ih _ (e ▸ h : P.width b < t) b rfl
  | succ n ih =>
    intro a ok
    suffices ∀ l, Acc Down l → ∀ a, P.view (n+1) a=l → P.Healthy a →
        Acc (P.Restricted Step (n+1)) a from this _ (ok _).accessible a rfl ok
    intro l good
    induction good with
    | intro l _ jh =>
      intro c eq v
      apply P.liftAcc Step n (ih c v) eq _ v preserves
      exact fun b d y => jh _ d b rfl y

theorem accessible (n : Nat) (Cap : σ → Prop)
    (preserves : ∀ b c, Step b c → P.Healthy c → P.Healthy b)
    (measure : ∀ b c, Step b c → Cap c → P.Healthy c → Cap b ∧ P.Descent n b c)
    {a : σ} (ok : P.Healthy a) (bound : Cap a) : Acc Step a := by
  have own := P.acc Step n preserves a ok
  induction own with
  | intro a _ ih =>
    constructor
    intro b mv
    have p := measure b a mv bound ok
    exact ih b ⟨mv,p.2⟩ (preserves b a mv ok) p.1

end Profile
end Columns
