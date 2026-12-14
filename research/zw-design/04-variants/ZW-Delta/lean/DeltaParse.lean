import DeltaWords

/- Adapted from the user’s ZW-r Lean proof, Parse.lean. -/

namespace ZWDelta
variable {a b c : Word} {X Y : Col} {s : Feed}

theorem Standard.truncate (ok : Standard (a++b)) : Standard a := by
  suffices all : ∀ n (v : Word), v.length=n → Standard (a++v) → Standard a
    from all b.length b rfl ok
  intro n
  induction n with
  | zero =>
    intro v eq p
    simpa [List.eq_nil_of_length_eq_zero eq] using p
  | succ n ih =>
    intro v eq st
    obtain ⟨u,x,rfl⟩ := to_snoc (a:=v) (by intro e; simp [e] at eq)
    rw [← List.append_assoc] at st
    exact ih u (by simpa using eq) (by simpa only [fs_last,write_zero,List.append_nil] using st.expand 0)

def CanRead (a : Word) (s : Feed) := ∀ m, Standard (a++part s m)

theorem CanRead.next (ready : CanRead a s) :
    CanRead (a++[s 0]) (shift s) := by
  intro m; simpa [part] using ready (m+1)

theorem CanRead.down (ready : CanRead a s) (big : 1<(s 0).h) :
    CanRead a (supply (s 0)) := by
  intro m
  have init : Standard (a++[s 0]) := ready 1
  have old := init.expand m
  rw [fs_last,write] at old
  have lt : m ≤ m*width (s 0) := Nat.le_mul_of_pos_right _ (live_width big)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
  rw [hk,part_more,←List.append_assoc] at old
  exact old.truncate

theorem Reads.build (v : Reads s b) (h : CanRead a s) : Standard (a++b) := by
  induction v generalizing a with
  | stop => exact h 0
  | next _ ih => simpa using ih h.next
  | down big _ ih => exact ih (h.down big)

theorem standard_iff : Standard a ↔ Reads top a := by
  refine ⟨fun h => h.reads,fun h => ?_⟩
  exact h.build (a:=[]) (fun n => Standard.seed n)

theorem Reads.cap (t : Reads s a) (eq : a=X::b) : X.h≤(s 0).h := by
  induction t with
  | stop => contradiction
  | next =>
    have e := (List.cons.inj eq).1
    simp [e]
  | down big _ ih =>
    have p := ih eq
    have q := supply_lt big
    omega

theorem Reads.head (t : Reads s (X::a)) : X.h≤(s 0).h := t.cap rfl

theorem Reads.eq (t : Reads s (X::a)) (hit : X.h=(s 0).h) :
    X=s 0 ∧ Reads (shift s) a := by
  cases t with
  | next rest => exact ⟨rfl,rest⟩
  | down big sub =>
    have bound := sub.head
    have st := supply_lt big
    omega

theorem Reads.lt (t : Reads s (X::a)) (small : X.h<(s 0).h) :
    1<(s 0).h ∧ Reads (supply (s 0)) (X::a) := by
  cases t with
  | next => omega
  | down big sub => exact ⟨big,sub⟩

theorem Reads.unique (t : Reads s a) (u : Reads s b) (eq : digits a=digits b) : a=b := by
  induction t generalizing b with
  | stop => simpa [digits] using eq
  | @next s x rest ih =>
    cases b with
    | nil => simp [digits] at eq
    | cons c b =>
      have q := List.cons.inj eq
      obtain ⟨rfl,sub⟩ := u.eq q.1.symm
      rw [ih sub q.2]
  | @down s x high sub ih =>
    cases b with
    | nil => simpa [digits] using eq
    | cons c b =>
      cases x with
      | nil => simp [digits] at eq
      | cons y z =>
        have h := (List.cons.inj eq).1
        have q := supply_lt high
        have r := sub.head
        exact ih (u.lt (by omega)).2 eq

theorem display_unique (a' : Standard a) (b' : Standard b) (eq : digits a=digits b) :
    a=b := a'.reads.unique b'.reads eq

end ZWDelta
