import Columns

/-! A logical relation for the one-column relation. Every slot has one
    value at *each* level. The dummy level 0 has only one possible value.
    The relation Gamma tests just one extension. It never consults
    private definitions or invokes itself at the same height. -/
namespace WBM.Control

def Val : Nat → Type
  | 0 => Unit
  | k+1 => Val k → Word → Nat → Prop

abbrev Env := (k : Nat) → Nat → Val k

def Agree (n : Nat) (α β : Env) := ∀ k i, i ≤ n → α k i = β k i
def Fits (β α : Env) (m : Wire) := ∀ k i j, m k i j → β k i = α k j
def Bound (w : Word) (m : Wire) := ∀ k i j, m k i j → j ≤ w.length

def TrueAt (α : Env) (k i j : Nat) (t : Word) (u : Nat) : Prop :=
  (α (k+1) i : Val k → Word → Nat → Prop) (α k j) t u

def Truth (w : Word) (α : Env) : Prop :=
  ∀ {k i j t u}, Token w k i j t u → TrueAt α k i j t u

def Lower (c b : Word) := Below (altitude c) (altitude b)
theorem lowerWF : WellFounded Lower := InvImage.wf altitude below_wf

def Test (b : Word) (prev : (c : Word) → Lower c b → Env → Prop) (β : Env) :=
  ∀ (c w : Word) (m : Wire) (α ξ : Env) (low : Lower c b),
    Add b c w m false → altitude w = altitude b → Agree b.length β α →
    Bound w m → prev c low ξ → Truth c ξ → Fits ξ α m → Acc Child w

def Gamma : Word → Env → Prop :=
  lowerWF.fix (C:=fun _ => Env → Prop) Test

theorem gamma_iff (b : Word) (β : Env) :
    Gamma b β ↔ Test b (fun c _ => Gamma c) β := by
  unfold Gamma
  rw [WellFounded.fix_eq (F:=Test)]

def Private (α : Env) (p k : Nat) : Val (k+1) :=
  fun (x : Val k) (b : Word) (u : Nat) =>
    ∃ β : Env, Gamma b β ∧ β k u = x ∧ (∀ l i, i < p → β l i = α l i)

def Entry (b w : Word) (m : Wire) (α : Env) : Prop :=
  Bound w m ∧ ∃ β : Env, Gamma b β ∧ Truth b β ∧ Fits β α m

structure Valid (w : Word) (α : Env) : Prop where
  edge : ∀ {b m}, Raw w b m → Entry b w m α
  mark : ∀ {k p}, Mark w (k+1) p → α (k+1) p = Private α p k

structure Sound (w : Word) (α : Env) : Prop where
  good : Acc Child w
  ext : Gamma w α
  truth : Truth w α

theorem Valid.arrived {w : Word} {α k i j t u} (ok : Valid w α)
    (arr : Arrived w k i j t u) : TrueAt α k i j t u := by
  obtain ⟨b,m,e,v,edge,prev,head,arg⟩ := arr
  obtain ⟨_,β,_,yes,fit⟩ := ok.edge edge
  have ae := fit _ _ _ head
  have av : β k v = α k j := by
    rcases arg with eq | h
    · subst k
      exact Subsingleton.elim (α:=Unit) _ _
    · exact fit _ _ _ h
  unfold TrueAt
  rw [← ae, ← av]
  exact yes prev

theorem Valid.link {w b : Word} {α m} (ok : Valid w α)
    (e : Link w b m) : ∃ β, Gamma b β ∧ Fits β α m := by
  cases e with
  | raw r =>
    obtain ⟨_,β,g,_,f⟩ := ok.edge r
    exact ⟨β,g,f⟩
  | @free k p v u own was cover =>
    have a := ok.arrived was
    unfold TrueAt at a
    rw [ok.mark own] at a
    change ∃ β : Env, Gamma b β ∧ β k u = α k v ∧ (∀ l i, i < p → β l i = α l i) at a
    obtain ⟨β,g,vv,prior⟩ := a
    refine ⟨β,g,?_⟩
    intro l i j e
    rcases cover l i j e with ⟨rfl,lt⟩ | ⟨rfl,rfl,rfl⟩
    · exact prior _ _ lt
    · exact vv

theorem Valid.truth {w : Word} {α} (ok : Valid w α) (ext : Gamma w α) :
    Truth w α := by
  intro k i j t u tok
  cases tok with
  | own mark u =>
    unfold TrueAt
    rw [ok.mark mark]
    exact ⟨α,ext,rfl,fun _ _ _ => rfl⟩
  | step edge prev first second =>
    exact ok.arrived ⟨_,_,_,_,edge,prev,first,second⟩

end WBM.Control
