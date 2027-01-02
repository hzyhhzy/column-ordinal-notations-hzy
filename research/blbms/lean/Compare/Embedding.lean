import Compare.Simulation
/-! The least holder gives an increasing map of all standard BTBMS expressions into one fixed BLBMS initial segment. -/
namespace BLBMS
open BTBMS BTBMS.Scan
namespace ScanRead
set_option autoImplicit false
variable {a b : Graph} {n m w p q r s t x y z i j k h d : Nat}
  {Q U V F G : Column} {H J B E : Forest} {X Y : List Column}
variable {D A : Stack} {L M W : Query} {o u : Option Nat}


theorem strict_minimum (F : BasicFacts) (g : IsStd B) (h : IsStd E)
    (v : LeastRead a (Candidate B)) (w : LeastRead b (Candidate E)) (l : B<E) :
    Less (canon a) (canon b) := by
  have p := reads_threshold F h w
  have q : Candidate B E := ⟨legal_std h,l.le⟩
  rcases earlier_state v.tree w.tree with z|z|z
  · exact z
  · have u := congrArg normalize z
    rw [normalize_canon,normalize_canon,v.ok.2.normalize,w.ok.2.normalize,
      v.openEnd.normal,w.openEnd.normal] at u
    subst b
    exact (l.ne (unique_at_minimum F (simulate F) g v q p)).elim
  exact (v.minimal ⟨w.toHolder,z⟩ ⟨_,q,p⟩).elim

noncomputable section
open Classical

def minimum (F : BasicFacts) (x : BTBMS.Std) : Graph :=
  choose (least_candidate F x.2)

theorem minimum_spec (F : BasicFacts) (x : BTBMS.Std) :
    LeastRead (minimum F x) (Candidate x.1) ∧ Less (canon (minimum F x)) (canon SeedRoom.shell) :=
  choose_spec (least_candidate F x.2)

def imageOf (F : BasicFacts) (x : BTBMS.Std) : Term :=
  ⟨_,F.std (minimum_spec F x).1.tree⟩

def ceiling : Term := ⟨_,SeedRoom.standard⟩

theorem below_ceiling (F : BasicFacts) (x : BTBMS.Std) :
    prior (imageOf F x) ceiling := (minimum_spec F x).2

theorem increasing (F : BasicFacts) (x y : BTBMS.Std) (h : BTBMS.Std.lt x y) :
    prior (imageOf F x) (imageOf F y) :=
  strict_minimum F x.2 y.2 (minimum_spec F x).1 (minimum_spec F y).1 h

theorem reflects (F : BasicFacts) (x y : BTBMS.Std) :
    prior (imageOf F x) (imageOf F y) ↔ BTBMS.Std.lt x y := by
  refine ⟨fun z => ?_,increasing F x y⟩
  rcases lt_trichotomy x.1 y.1 with l|l|l
  · exact l
  · have r : x=y := Subtype.ext l
    subst y
    exact (Less.irrefl _ z).elim
  exact (Less.asymm z (increasing F y x l)).elim

def embedding (F : BasicFacts) : BTBMS.Std.lt ↪r prior where
  toFun := imageOf F
  inj' := by
    intro x y w
    rcases lt_trichotomy x.1 y.1 with l|l|l
    · have h := increasing F x y l
      rw [w] at h; exact (Less.irrefl _ h).elim
    · exact Subtype.ext l
    have h := increasing F y x l
    rw [w] at h;exact (Less.irrefl _ h).elim
  map_rel_iff' := reflects F _ _

#print axioms embedding
end

end ScanRead
end BLBMS
