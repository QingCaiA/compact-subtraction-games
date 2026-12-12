import Std

/-!
Elementary growth estimates for the period family. Constants, exponents and
thresholds are unrestricted natural numbers, including zero.
-/

namespace Counter

private theorem square_le_pow_two (k : Nat) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 3
    · subst k
      decide
    have hk' : 4 ≤ k := by omega
    have hs := ih hk'
    have ha := Nat.mul_le_mul_left k hk'
    rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
    omega

/-- Eventually even the factor 2^n alone outgrows any fixed monomial
in the largest subtraction. The threshold is explicit. -/
theorem eventually_exceeds (C d n : Nat) (hn : 2^(C + 13*d + 4) ≤ n) :
    C * (192*n-120)^d < 2^n := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
  let k := n.log2
  have hk : C + 13*d + 4 ≤ k := (Nat.le_log2 hn0).mpr hn
  have hexp : C + (13+k)*d < n := by
    have hk2 : k*k ≤ n :=
      Nat.le_trans (square_le_pow_two k (by omega)) (Nat.log2_self_le hn0)
    have haux := Nat.mul_le_mul_left k (show d+1 ≤ k by omega)
    rw [Nat.mul_add, Nat.mul_one] at haux
    rw [Nat.add_mul]
    omega
  have hbound : 192*n-120 ≤ 2^(13+k) := by
    have h := Nat.mul_le_mul (show 192 ≤ 2^12 by decide)
      (Nat.le_of_lt (show n < 2^(k+1) from Nat.lt_log2_self))
    rw [← Nat.pow_add, show 12+(k+1) = 13+k by omega] at h
    omega
  calc
    C * (192*n-120)^d ≤ 2^C * (2^(13+k))^d :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hbound d)
    _ = 2^(C+(13+k)*d) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ < 2^n := Nat.pow_lt_pow_right (by decide) hexp

/-- For every polynomial envelope and every lower cutoff on the maximum
move, this family has a period above that envelope beyond the cutoff. -/
theorem growth (C d N : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ N ≤ 192*n-120 ∧ C * (192*n-120)^d < 192*n*2^n := by
  let n := max (2^(C + 13*d + 4)) (N+2)
  have hn : 2 ≤ n := by unfold n; omega
  refine ⟨n, hn, by unfold n; omega, ?_⟩
  exact Nat.lt_of_lt_of_le (eventually_exceeds C d n (by unfold n; omega))
    (Nat.le_mul_of_pos_left _ (by omega))

end Counter
