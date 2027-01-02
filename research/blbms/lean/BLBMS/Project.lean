import BLBMS.Terminal
/-! Chronological prefixes. An entrance contributes only its root
at the moment it is read. A side head contributes its entire height. -/
namespace BLBMS
set_option autoImplicit false

variable {a b : Graph} {r t h i j k x y z l u v n : Nat}
variable {p q w : Frame} {e f g : Event}


theorem ClearAt.through (s : ClearAt a x) : Safe a (past a x) := by
  intro z v m
  rcases Nat.lt_trichotomy z x with k|rfl|k
  · apply Nat.le_of_not_lt; intro b
    by_cases l : x < a.length
    · exact s _ ⟨k,Nat.lt_trans (past_gt l) b⟩ m
    have e : past a x = a.length := by simp [past,interval,show a.length-(x+1) = 0 by omega]
    exact Nat.not_lt_of_ge (past_le _ _) (e ▸ b)
  · exact Nat.le_refl _
  exact (show Within a x z from ⟨k,v⟩).nested

theorem ClearAt.after (s : ClearAt a x) (h : ¬marked a x) : Safe a (x+1) := by
  intro z v m
  have l : z<x := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ v) (fun k => h (k ▸ m))
  exact Nat.le_of_not_lt fun k => s _ ⟨l,by omega⟩ m

theorem Same.clear (m : Same a b n) (h : x<n) (v : ClearAt a x) : ClearAt b x := by
  intro z q
  exact fun e => v _ ((m.key.within h).mpr q) ((m.mark (Nat.lt_trans q.1 h)).mpr e)

theorem Window.site_eq (m : Window a b n) (h : x<n) : site a x=site b x := by
  rw [site,site,m.kind h,m.own h]

theorem Window.base_eq (m : Window a b n) (h : e.atV<n) : e.base a=e.base b := by
  cases e
  · rfl
  exact m.site_eq h

theorem Window.lt_iff (m : Window a b n) (l : e.atV<n) (k : f.atV<n) :
    Event.lt a e f ↔ Event.lt b e f := by
  rw [Event.lt,Event.lt,m.base_eq l,m.base_eq k]
  cases e <;> cases f <;> try rfl
  rename_i x y
  simp only [Event.inside,m.site_eq (show x < n from l)]

namespace Frame
def Edge (p : Frame) : Event → Nat
  | .start r => r+1
  | .slot x =>
    if (cell p.a x).column then past p.a x
    else if x<p.tip ∧ p.tip < past p.a x then x+1 else past p.a x

def closing (a : Graph) : Event → Bool
  | .start _ => false
  | .slot x => (cell a x).column

def trim (p : Frame) (e : Event) : Frame :=
  ⟨p.a.take (p.Edge e),e.base p.a,closing p.a e⟩

theorem edge_head (h : IsHead p.a x) (v : ¬p.Enter x) : p.Edge (.slot x) = past p.a x := by
  simp only [Edge,h.kind,Bool.false_eq_true,↓reduceIte,if_neg
    (show ¬ (x<p.tip ∧ p.tip < past p.a x) from v)]

theorem edge_enter (h : IsHead p.a x) (v : p.Enter x) : p.Edge (.slot x) = x+1 := by
  simp only [Edge,h.kind,Bool.false_eq_true,↓reduceIte,if_pos
    (show x<p.tip ∧ p.tip < past p.a x from v)]

theorem edge_end (p : Frame) (h : IsCol p.a r) : p.Edge (.slot r) = past p.a r := by
  simp [Edge,h.kind]

theorem Live.edge (m : p.Live e) (s : Ok p) :
    e.atV < p.Edge e ∧ p.Edge e ≤ past p.a (e.base p.a) ∧ Safe p.a (p.Edge e) := by
  have v := m.clear s
  have w := m.bound s
  cases e with
  | start r => exact ⟨Nat.lt_succ_self _,past_gt w,v.after ((m.row.col s).clear s.form)⟩
  | slot x =>
    change x < p.a.length at w
    rcases vertex w with k|h
    · rw [edge_end p k,Event.base,k.site_eq]
      exact ⟨past_gt w,Nat.le_refl _,v.through⟩
    rw [Event.base,h.site_eq]
    have g := (h.attached s.form.scope).nested
    by_cases l : p.Enter x
    · rw [edge_enter h l]
      exact ⟨Nat.lt_succ_self _,Nat.le_trans (past_gt w) g,v.after (s.clear _ l)⟩
    rw [edge_head h l]
    exact ⟨past_gt w,g,v.through⟩

theorem Live.fits (m : p.Live e) (s : Ok p) : p.Edge e ≤ p.a.length :=
  Nat.le_trans (m.edge s).2.1 (past_le _ _)

theorem Live.size (m : p.Live e) (s : Ok p) : (p.trim e).a.length=p.Edge e :=
  (List.length_take).trans (Nat.min_eq_left (m.fits s))

theorem Live.same (m : p.Live e) (s : Ok p) : Same p.a (p.trim e).a (p.Edge e) :=
  (prefix_same (m.fits s)).symm

theorem Live.project (m : p.Live e) (s : Ok p) : Ok (p.trim e) := by
  have l := m.same s
  have v := Nat.lt_of_le_of_lt (Event.base_le p.a e) (m.edge s).1
  exact ⟨⟨s.valid.1.take (m.edge s).2.2 (m.fits s),(Clip.take _ _).finished s.valid.2⟩,
    l.key.col v (m.row.col s),past_take _ _ _ (m.edge s).2.1,l.clear v (m.row.clear s)⟩

theorem Live.terminal (m : p.Live e) (s : Ok p) : (p.trim e).Last e := by
  have h := m.bound s
  have w := (m.edge s).1
  cases e with
  | start r => exact ⟨rfl,rfl,(m.size s).symm⟩
  | slot x =>
    rcases vertex (show x<p.a.length from h) with k|k
    · exact .inl ⟨k.site_eq.symm,k.kind⟩
    have a : x ∈ heads p.a (site p.a x) := k.site_eq.symm ▸ k.at_owner s.form.scope
    refine .inr ⟨((m.same s).key.mem w).mp a,k.kind,past_take _ _ _ ?_⟩
    by_cases v : p.Enter x
    · rw [edge_enter k v]; exact past_gt k.bound
    rw [edge_head k v]; exact Nat.le_refl _

end Frame
end BLBMS
