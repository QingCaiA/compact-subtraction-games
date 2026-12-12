import Counter.Period
import Counter.Growth

/-! Bounds in terms of the largest subtraction, with cardinality fixed. -/

namespace Counter

set_option maxRecDepth 10000
set_option exponentiation.threshold 2500

theorem rate {n : Nat} (hn : 2 ≤ n) :
    let M := extra n
    period n = (M+120) * 2^((M+120)/192) ∧
    2^M ≤ (period n)^192 ∧ period n ≤ 2^M := by
  dsimp only [period,extra,q,offset]
  refine ⟨?_,?_,?_⟩
  · rw [show 192*n-120+120 = 192*n by omega, Nat.mul_div_cancel_left _ (by decide)]
  · calc
      2^(192*n-120) ≤ 2^(n*192) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2^n)^192 := Nat.pow_mul ..
      _ ≤ (192*n*2^n)^192 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega)) _
  · have h := Nat.mul_le_mul (show 192 ≤ 2^12 by decide)
      (Nat.le_of_lt (Nat.lt_two_pow_self (n := n)))
    calc
      192*n*2^n ≤ 2^12*2^n*2^n := Nat.mul_le_mul_right _ h
      _ = 2^(12+n+n) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ 2^(192*n-120) := Nat.pow_le_pow_right (by decide) (by omega)

theorem conjecture_one (N : Nat) :
    ∃ (S : List Nat) (M p : Nat), N ≤ M ∧ S.Nodup ∧ S.length = 34 ∧
      M ∈ S ∧ (∀ s ∈ S, 0 < s ∧ s ≤ M) ∧ Rules S (loss S) ∧
      Exact (loss S) p ∧ 2^M ≤ p^192 ∧ p ≤ 2^M := by
  let n := N+2
  have hn : 2 ≤ n := by unfold n; omega
  obtain ⟨nd,len,mem,bnd⟩ := move_spec hn
  exact ⟨moves n,extra n,period n,by unfold extra q offset n; omega,
    nd,len,mem,bnd,plays (positive hn),outcome hn,(rate hn).2⟩

theorem no_polynomial (C d N : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ N ≤ extra n ∧
      (moves n).Nodup ∧ (moves n).length = 34 ∧ extra n ∈ moves n ∧
      (∀ s ∈ moves n, 0 < s ∧ s ≤ extra n) ∧ Exact (loss (moves n)) (period n) ∧
      ∀ p, 0 < p → Tail (loss (moves n)) p → C * (extra n)^d < p := by
  obtain ⟨n,hn,hN,hlt⟩ := growth C d N
  obtain ⟨nd,len,mem,bnd⟩ := move_spec hn
  exact ⟨n,hn,hN,nd,len,mem,bnd,outcome hn,fun p hp ht =>
    Nat.lt_of_lt_of_le hlt ((least (outcome hn)).2 p hp ht)⟩

theorem examples :
    (extra 2 = 264 ∧ Exact (loss (moves 2)) 1536) ∧
    (extra 10 = 1800 ∧ Exact (loss (moves 10)) 1966080) :=
  ⟨⟨rfl,outcome (n:=2) (by decide)⟩,⟨rfl,outcome (n:=10) (by decide)⟩⟩

end Counter
