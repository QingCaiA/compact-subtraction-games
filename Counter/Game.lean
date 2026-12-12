import Counter.Digits

/-! Normal play. True denotes a loss. The recursion has no initial data. -/

namespace Counter

def loss (S : List Nat) (h : Nat) : Bool :=
  !S.any fun s => if _ : 0 < s ∧ s ≤ h then loss S (h-s) else false
termination_by h
decreasing_by omega

def Hit (S : List Nat) (f : Nat → Bool) (h : Nat) :=
  ∃ k s, s ∈ S ∧ k + s = h ∧ f k = true

def Rules (S : List Nat) (f : Nat → Bool) :=
  ∀ h, f h = true ↔ ¬ Hit S f h

theorem plays {S : List Nat} (pos : ∀ s ∈ S, 0 < s) : Rules S (loss S) := by
  intro h
  rw [loss, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true]
  apply not_congr
  constructor
  · rintro ⟨s, hs, e⟩
    split at e
    · exact ⟨h-s, s, hs, by omega, e⟩
    · contradiction
  · rintro ⟨k,s,hs,rfl,hk⟩
    exact ⟨s, hs, by simp [pos s hs,hk]⟩

theorem unique {S : List Nat} (pos : ∀ s ∈ S, 0 < s)
    {f g} (hf : Rules S f) (hg : Rules S g) : f = g := by
  funext h
  induction h using Nat.strongRecOn with
  | ind h ih =>
    apply Bool.eq_iff_iff.mpr
    rw [hf h, hg h]
    apply not_congr
    constructor
    · rintro ⟨k,s,hs,hk,e⟩
      have := pos s hs
      exact ⟨k,s,hs,hk,(ih k (by omega)).symm.trans e⟩
    · rintro ⟨k,s,hs,hk,e⟩
      have := pos s hs
      exact ⟨k,s,hs,hk,(ih k (by omega)).trans e⟩

def Tail {α : Type} (f : Nat → α) (p : Nat) :=
  ∃ N, ∀ i, N ≤ i → f (i+p) = f i

def Exact {α : Type} (f : Nat → α) (p : Nat) :=
  0 < p ∧ (∀ i, f (i+p) = f i) ∧ ∀ d, Tail f d → p ∣ d

end Counter
