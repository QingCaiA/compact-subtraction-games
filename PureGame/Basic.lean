import Std

/-! The wall rule: play is normal and no move may overshoot the heap. -/

namespace PureGame

def Positive (S : Nat → Prop) := ∀ s, S s → 0 < s

def Bounded (S : Nat → Prop) := ∃ M, ∀ s, S s → s ≤ M

def IsSG (S : Nat → Prop) (g : Nat → Nat) : Prop :=
  ∀ n, (∀ s, S s → s ≤ n → g (n-s) ≠ g n) ∧
    ∀ v, v < g n → ∃ s, S s ∧ s ≤ n ∧ g (n-s) = v

def Pure {α : Sort u} (f : Nat → α) (d : Nat) : Prop :=
  0 < d ∧ ∀ n, f (n+d) = f n

def Tail {α : Sort u} (f : Nat → α) (d : Nat) : Prop :=
  0 < d ∧ ∃ N, ∀ n, N ≤ n → f (n+d) = f n

def Least {α : Sort u} (f : Nat → α) (d : Nat) : Prop :=
  Tail f d ∧ ∀ p, Tail f p → d ≤ p

theorem unique {S g h} (hs : Positive S) (hg : IsSG S g) (hh : IsSG S h) : g = h := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e : ∀ s, S s → s ≤ n → g (n-s) = h (n-s) := by
      intro s ss sn
      have := hs s ss
      exact ih _ (by omega)
    rcases Nat.lt_trichotomy (g n) (h n) with l|l|l
    · obtain ⟨s, ss, sn, eq⟩ := (hh n).2 _ l
      exact False.elim ((hg n).1 s ss sn ((e s ss sn).trans eq))
    · exact l
    · obtain ⟨s, ss, sn, eq⟩ := (hg n).2 _ l
      exact False.elim ((hh n).1 s ss sn ((e s ss sn).symm.trans eq))

end PureGame
