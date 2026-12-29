import BLBMS.RawSound
/-! The star correspondence for every successful finite history,
including intermediate cuts used to analyse the generated order. -/
namespace BLBMS
set_option autoImplicit false

def Healthy (a : Graph) := Sound a ∧ Finished a
def Realized (a : Graph) := ∃ b, Healthy b ∧ a = canon b

variable {a b : Graph} {x y n : Nat}

theorem Seed.sound (n : Nat) : Sound (seed n) := by
  refine ⟨coherent n,?_⟩
  intro x h _ m
  obtain ⟨k,l,rfl⟩ := head_iff h
  rw [marked,(pair l).2] at m
  contradiction

theorem Seed.healthy (n : Nat) : Healthy (seed n) := ⟨sound _,finished _⟩

theorem Sound.raw (g : Sound a) (s : Finished a) (e : Exposed a) (n : Nat) :
    Sound (rawFS a n) := by
  dsimp only [rawFS]
  split
  · apply g.take _ (Nat.sub_le _ _)
    intro x v m
    have := e (Nat.lt_of_lt_of_le v (Nat.sub_le _ _)) m
    omega
  rename_i h
  split
  · exact (special_ready s e (by simpa using h) (by assumption)).many g _
  exact (ordinary_ready s (Bool.eq_false_iff.mpr (by assumption))).sound g e n

theorem Healthy.norm (s : Healthy a) : Healthy (BLBMS.norm a) :=
  ⟨s.1.norm,(norm_clip _).finished s.2⟩

theorem Healthy.active (s : Healthy a) : Healthy (normalize a) := by
  rw [s.2.normalize]; exact s.norm

theorem Healthy.cut (s : Healthy a) (n : Nat) : Healthy (BLBMS.norm (a.take n)) :=
  ⟨s.1.cut n,((Clip.take _ _).trans (norm_clip _)).finished s.2⟩

theorem Complete.healthy (p : Complete a b) (s : Sound a) : Healthy b :=
  ⟨p.sound s,p.finished s.toCoherent⟩

theorem Healthy.result (s : Healthy a) (u : Next (canon a) n b) :
    ∃ c, Complete (rawFS (normalize a) n) c ∧ Healthy c ∧ b = canon c := by
  obtain ⟨c,k,_,m⟩ := s.2.result u
  exact ⟨_,k,k.healthy (s.active.1.raw s.active.2 s.2.exposed n),m⟩

theorem Realized.start (n : Nat) : Realized (BLBMS.start n) :=
  ⟨_,Seed.healthy n,start_eq_canon _⟩

theorem Realized.active (s : Realized a) : Healthy (normalize a) := by
  obtain ⟨b,H,rfl⟩ := s
  rw [normalize_canon]; exact H.active

theorem Realized.prefix (s : Realized a) (u : Prefix b a) : Realized b := by
  obtain ⟨c,g,rfl⟩ := s
  obtain ⟨n,rfl⟩ := u
  rw [cut_canon]
  have l := (norm_clip (c.take n)).canon
  rw [length_norm,cut,List.take_length] at l
  exact ⟨_,g.cut n,l.symm⟩

theorem Realized.move (s : Realized a) (m : Move b a) : Realized b := by
  rcases m with ⟨n,u⟩|⟨p,_⟩
  · obtain ⟨c,H,rfl⟩ := s
    obtain ⟨z,_,g,v⟩ := H.result u
    exact ⟨_,g,v⟩
  exact s.prefix p

theorem Realized.reach (s : Realized a) (m : Reach a b) : Realized b := by
  induction m with
  | here => exact s
  | more m _ ih => exact ih (s.move m)

theorem InTree.realized (p : InTree a) : Realized a := by
  obtain ⟨n,m⟩ := p
  exact (Realized.start n).reach m

theorem InTree.healthy (p : InTree a) : Healthy (normalize a) := p.realized.active

theorem Standard.sound (p : Standard a) : Sound (normalize a) := p.tree.healthy.1

theorem Standard.star (p : Standard a) (e : IsHead (normalize a) x) (m : marked (normalize a) x) :
    Twin (normalize a) (dest (normalize a) x) x := p.sound.twin e m

theorem Standard.star_chain (p : Standard a) (e : IsHead (normalize a) x)
    (q : Ray (normalize a) x n y true) : Twin (normalize a) y x := p.sound.chain e q

end BLBMS
