import DeltaCell

/- Adapted from the user’s ZW-r Lean proof, Words.lean. -/

/-! Actual, executable words are stored in display order.  No truncation or
resource bound is part of the definition. -/
namespace ZWDelta
def shift (s : Feed) : Feed := fun j => s (j+1)

def part (s : Feed) : Nat → Word
  | 0 => []
  | n+1 => s 0 :: part (shift s) n

/-- Top[n]. -/
def S (n : Nat) : Word := part top n

def write (X : Col) (n : Nat) := part (supply X) (n * width X)

def fs (a : Word) (n : Nat) : Word :=
  match a.getLast? with
  | none => []
  | some X => a.dropLast ++ write X n

def digits (a : Word) := a.map Col.h

inductive Standard : Word → Prop
 | seed (n) : Standard (S n)
 | expand {a} (ok : Standard a) (n) : Standard (fs a n)

/-- A stream description of the same domain, convenient for reading
the bare numeric words from left to right. -/
inductive Reads : Feed → Word → Prop
 | stop {s} : Reads s []
 | next {s a} (rest : Reads (shift s) a) : Reads s (s 0 :: a)
 | down {s a} (big : 1<(s 0).h) (sub : Reads (supply (s 0)) a) : Reads s a

variable {a b : Word} {X : Col} {s t : Feed} {m n : Nat}

@[simp] theorem part_len (s n) : (part s n).length=n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [part,ih]

theorem part_more (s m n) :
    part s (m+n) = part s m ++ part (fun k => s (k+m)) n := by
  induction m generalizing s with
  | zero => simp [part]
  | succ m ih =>
    rw [Nat.succ_add,part,part,ih,List.cons_append]
    simp only [shift,Nat.add_assoc]

@[simp] theorem fs_last (a : Word) (X n) : fs (a++[X]) n = a++write X n := by
  simp [fs,List.getLast?_append]

@[simp] theorem write_zero (X) : write X 0=[] := by simp [write,part]
@[simp] theorem width_lit (X) : width X=0 ↔ X.h≤1 := by
  cases X with
  | one => simp [width]
  | cell l z p w =>
    have h := pos p
    cases l <;> simp [width] <;> omega

theorem live_width (h : 1<X.h) : 1≤width X :=
  Nat.pos_of_ne_zero (fun eq => Nat.not_le_of_lt h ((width_lit X).mp eq))

theorem fs_len (a : Word) (X n) :
    (fs (a++[X]) n).length=a.length+n*width X := by simp [write]

theorem fs_start (a : Word) (X m n) (mn : m≤n) :
    ∃ z, fs (a++[X]) n=fs (a++[X]) m ++ z := by
  have sm := Nat.mul_le_mul_right (width X) mn
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le sm
  simp only [fs_last,write,eq,part_more,List.append_assoc]
  exact ⟨_,rfl⟩

theorem part_read (s n) : Reads s (part s n) := by
  induction n generalizing s with
  | zero => exact .stop
  | succ n ih => exact .next (ih _)

theorem Reads.rewrite (ok : Reads s b) (eq : b=a++[X]) (n) :
    Reads s (a++write X n) := by
  induction ok generalizing a with
  | stop => simp at eq
  | @down s b high _ ih => exact .down high (ih eq)
  | @next s b rest ih =>
    cases a with
    | cons H a =>
      obtain ⟨rfl,r⟩ := List.cons.inj eq
      exact .next (ih r)
    | nil =>
      simp at eq
      rw [←eq.1,List.nil_append]
      by_cases high : 1<(s 0).h
      · exact .down high (part_read _ _)
      · rw [write,(width_lit _).mpr (by omega),Nat.mul_zero]
        exact .stop

theorem to_snoc (ne : a≠[]) : ∃ b X, a=b++[X] := by
  induction a with
  | nil => contradiction
  | cons c a ih =>
    by_cases e : a=[]
    · exact ⟨[],c,by rw [e];rfl⟩
    obtain ⟨b,x,eq⟩ := ih e
    exact ⟨c::b,x,by rw [eq];rfl⟩

theorem Reads.step (ok : Reads s a) (n) : Reads s (fs a n) := by
  by_cases ne : a=[]
  · subst a; exact .stop
  obtain ⟨b,X,rfl⟩ := to_snoc ne
  rw [fs_last]; exact ok.rewrite rfl n

theorem Standard.reads (st : Standard a) : Reads top a := by
  induction st with
  | seed => exact part_read _ _
  | expand _ n ih => exact ih.step n

end ZWDelta
