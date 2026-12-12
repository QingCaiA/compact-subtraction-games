import Counter.Data

/-! A move between two losses is impossible. Each selected win therefore
    requires at least one move from a small certified list. -/
namespace Counter.Inverse

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem bits_eq (i : Nat) (hi : i < 2100) : bitmap.testBit i = loss (moves 2) i := by
  have cert : ∀ j ∈ List.range 2100, bitmap.testBit j = pattern 2 j := by
    decide +kernel
  rw [actual (n:=2) (by decide)]
  exact cert i (List.mem_range.mpr hi)

theorem bits_ok (i : Nat) : bitmap.testBit i = true →
    i < 2100 ∧ loss (moves 2) i = true := by
  intro hi
  have lt : i < 2100 := by
    apply Nat.lt_of_not_ge
    intro he
    have e : bitmap >>> 2100 = 0 := by decide +kernel
    have h := Nat.testBit_shiftRight (i:=2100) (j:=i-2100) bitmap
    rw [e, Nat.add_sub_of_le he,hi] at h
    simp at h
  exact ⟨lt,(bits_eq i lt).symm.trans hi⟩

def diff : List Nat → Nat
  | [] => 0
  | i::is => (bitmap >>> i) ||| diff is

theorem diff_ok (is : List Nat) (s : Nat) :
    (diff is).testBit s = true ↔ ∃ i ∈ is, bitmap.testBit (i+s) = true := by
  induction is with
  | nil => simp [diff]
  | cons a as ih => simp [diff,Nat.testBit_or,Nat.testBit_shiftRight,ih]

def bad := diff ((List.range 2100).filter bitmap.testBit)

theorem demands : ∀ i ∈ rows, i < 2100 ∧ bitmap.testBit i = false ∧
    ∀ k ∈ List.range (i+1), bitmap.testBit k = true →
      bad.testBit (i-k) = true ∨ i-k ∈ options i := by
  decide +kernel

end Counter.Inverse
