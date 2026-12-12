import Std

/-! Binary counter arithmetic adapted from exponential-subtraction-games, including the first frame. -/

namespace Counter

def lag (f : Nat → Bool) (d t : Nat) : Bool :=
  if d ≤ t then f (t-d) else false

def val : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat + 2 * val bs

def bits (n : Nat) (col : Nat → Bool) := (List.range n).map col

/-- Low digit first, read from `t` for exactly `m` rows. -/
def window (m : Nat) (f : Nat → Bool) (t : Nat) : Nat :=
  val (bits m fun j => f (t+j))

private theorem window_succ (m : Nat) (f : Nat → Bool) (t : Nat) :
    window (m+1) f t = (f t).toNat + 2 * window m f (t+1) := by
  simp only [window, bits, List.range_succ_eq_map, List.map_cons, List.map_map,
    val, Nat.add_zero, Function.comp_def]
  simp only [Nat.add_assoc, Nat.add_comm 1, Nat.succ_eq_add_one]

private theorem window_bound (m : Nat) (f : Nat → Bool) (t : Nat) :
    window m f t < 2^m := by
  induction m generalizing t with
  | zero => simp [window, bits, val]
  | succ m ih =>
    have h := ih (t+1)
    rw [window_succ, Nat.pow_succ]
    cases f t <;> simp <;> omega

private theorem window_zero (m : Nat) (f : Nat → Bool) (t : Nat)
    (h : ∀ j, j < m → f (t+j) = false) : window m f t = 0 := by
  induction m generalizing t with
  | zero => rfl
  | succ m ih =>
    rw [window_succ, ih (t+1) (fun j hj => by
      rw [Nat.add_right_comm]
      exact h (j+1) (by omega)), show f t = false from h 0 (by omega)]
    rfl

private theorem window_same {m t u : Nat} {f : Nat → Bool}
    (h : window m f t = window m f u) :
    ∀ j, j < m → f (t+j) = f (u+j) := by
  induction m generalizing t u with
  | zero => omega
  | succ m ih =>
    rw [window_succ, window_succ] at h
    have he : f t = f u ∧ window m f (t+1) = window m f (u+1) := by
      cases ht : f t <;> cases hu : f u <;> simp [ht, hu] at h ⊢ <;> omega
    intro j hj
    cases j with
    | zero => exact he.1
    | succ j =>
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm,
        Nat.add_right_comm u]
      exact ih he.2 j (by omega)

/-- Telescoping the carries does not assume that the last carry is used. -/
private theorem window_add (X C B H : Nat → Bool)
    (b : ∀ t, B t = xor (X t) (C t))
    (h : ∀ t, H t = (X t && C t))
    (t m : Nat) (link : ∀ j, j+1 < m → C (t+j+1) = H (t+j)) :
    ∃ z : Nat, window m B t + 2^m * z = window m X t + (C t).toNat := by
  have one (i : Nat) :
      (B i).toNat + 2*(H i).toNat = (X i).toNat + (C i).toNat := by
    rw [b, h]
    cases X i <;> cases C i <;> decide
  induction m generalizing t with
  | zero =>
    exact ⟨(C t).toNat, by simp [window, bits, val]⟩
  | succ m ih =>
    have lead := one t
    rw [window_succ, window_succ, Nat.pow_succ]
    cases m with
    | zero =>
      exact ⟨(H t).toNat, by simpa [window, bits, val] using lead⟩
    | succ m =>
      obtain ⟨z, hz⟩ := ih (t+1) (fun j hj => by
        rw [Nat.add_right_comm t 1 j]
        exact link (j+1) (by omega))
      rw [show C (t+1) = H t from link 0 (by omega)] at hz
      refine ⟨z, ?_⟩
      rw [Nat.mul_right_comm _ 2 z]
      omega

/-- The inputs to frame `k` record its index modulo the counter size.
    In particular the inputs vanish again after the last frame. -/
private theorem frames {n : Nat} (T B H : Nat → Bool)
    (s : ∀ t, T t = true ↔ n ∣ t)
    (b : ∀ t, B t = xor (lag B n t) (T t || lag H 1 t))
    (h : ∀ t, H t = (lag B n t && (T t || lag H 1 t))) :
    (∀ k, window n B (n*k) = (k+1)%2^n) ∧
    (∀ k, window n (lag B n) (n*k) = k%2^n) := by
  let X := lag B n
  let C := fun t => T t || lag H 1 t
  have inc (k : Nat) : window n B (n*k) = (window n X (n*k)+1)%2^n := by
    have first : C (n*k) = true := by
      simp [C, (s _).mpr (Nat.dvd_mul_right n k)]
    have link (j : Nat) (hj : j+1 < n) : C (n*k+j+1) = H (n*k+j) := by
      have ht : ¬T (n*k+j+1) = true := by
        rw [Nat.add_assoc, s, ← Nat.dvd_add_iff_right (Nat.dvd_mul_right n k)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hj
      simp [C, ht, lag]
    obtain ⟨z, hz⟩ := window_add X C B H b h (n*k) n link
    rw [first] at hz
    change _ = _ + 1 at hz
    rw [← hz, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (window_bound _ _ _)]
  have prev (k : Nat) : window n X (n*(k+1)) = window n B (n*k) := by
    have eq : (fun j => X (n*(k+1)+j)) = (fun j => B (n*k+j)) := by
      funext j
      simp [X, lag, Nat.mul_succ, Nat.add_right_comm (n*k) n j]
    exact congrArg (fun f => val (bits n f)) eq
  have input (k : Nat) : window n X (n*k) = k%2^n := by
    induction k with
    | zero =>
      rw [Nat.zero_mod]
      apply window_zero
      intro j hj
      simp [X, lag, Nat.not_le_of_gt hj]
    | succ k ih =>
      rw [prev, inc, ih, Nat.mod_add_mod]
  exact ⟨fun k => by rw [inc, input, Nat.mod_add_mod], input⟩

private theorem inputs {n : Nat} (hn : 2 ≤ n) (X : Nat → Bool)
    (r : ∀ k, window n X (n*k) = k%2^n) (t : Nat) : X (t+n*2^n) = X t := by
  let k := t/n
  let j := t%n
  have he : window n X (n*(k+2^n)) = window n X (n*k) := by
    rw [r, r, Nat.add_mod_right]
  have h := window_same he j (Nat.mod_lt t (by omega))
  have ht : n*k+j = t := Nat.div_add_mod t n
  rw [Nat.mul_add, Nat.add_right_comm, ht] at h
  exact h

/-- The frame-start marker masks any incoming carry, even when the
    preceding output carry differs from the virtual initial one. -/
private theorem carries {n : Nat} (T X H : Nat → Bool)
    (s : ∀ t, T t = true ↔ n ∣ t)
    (x : ∀ t, X (t+n*2^n) = X t)
    (h : ∀ t, H t = (X t && (T t || lag H 1 t))) (t : Nat) :
    (T (t+n*2^n) || lag H 1 (t+n*2^n)) = (T t || lag H 1 t) := by
  have ht (i : Nat) : T (i+n*2^n) = T i := by
    apply Bool.eq_iff_iff.mpr
    rw [s, s, ← Nat.dvd_add_iff_left (Nat.dvd_mul_right n (2^n))]
  induction t with
  | zero =>
    rw [ht, (s 0).mpr (Nat.dvd_zero _)]
    rfl
  | succ t ih =>
    rw [ht]
    have hh : H (t+n*2^n) = H t := by
      rw [h, h t, x, ih]
    have hp : lag H 1 (t+1+n*2^n) = lag H 1 (t+1) := by
      rw [Nat.add_right_comm]
      simp [lag, hh]
    rw [hp]


/-- The start signal and its look-ahead complement. -/
def pulse (n t : Nat) := decide (n ∣ t)
def rest (n t : Nat) := !(pulse n (t+1))

theorem pulse_spec (n t : Nat) : pulse n t = true ↔ n ∣ t := by simp [pulse]

theorem pulse_eq (n t : Nat) : pulse n t = !(lag (rest n) 1 t) := by
  cases t <;> simp [lag, rest, pulse]

theorem rest_eq {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    rest n t = !(lag (pulse n) (n-1) t) := by
  unfold rest lag
  by_cases le : n-1 ≤ t
  · rw [ite_eq_left le]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [pulse_spec, pulse_spec, show t+1 = t-(n-1)+n by omega]
    exact (Nat.dvd_add_iff_left (Nat.dvd_refl n)).symm
  · simp [le, pulse, Nat.not_dvd_of_pos_of_lt (show 0 < t+1 by omega)
      (show t+1 < n by omega)]

theorem spaced {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    pulse n t = true → rest n t = true := by
  intro e
  have h := (pulse_spec _ _).mp e
  simp [rest, pulse, ← Nat.dvd_add_iff_right h, Nat.not_dvd_of_pos_of_lt
    (show 0 < 1 by decide) (show 1 < n by omega)]

/-- The two outputs are the new bit and its carry. -/
def serial (n t : Nat) : Bool × Bool :=
  let x := if _ : 0 < n ∧ n ≤ t then (serial n (t-n)).1 else false
  let c := pulse n t || (if _ : 1 ≤ t then (serial n (t-1)).2 else false)
  (xor x c, x && c)
termination_by t
decreasing_by all_goals omega

def bit (n t : Nat) := (serial n t).1
def carry (n t : Nat) := (serial n t).2
def old (n : Nat) := lag (bit n) n
def cin (n t : Nat) := pulse n t || lag (carry n) 1 t

theorem serial_eq {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    bit n t = xor (old n t) (cin n t) ∧
    carry n t = (old n t && cin n t) := by
  unfold bit carry
  rw [serial]
  simp [old, cin, lag, bit, carry, show 0 < n by omega]

theorem words {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    val (bits n fun j => bit n (n*k+j)) = (k+1)%2^n :=
  (frames (pulse n) (bit n) (carry n) (pulse_spec n)
    (fun t => (serial_eq hn t).1) (fun t => (serial_eq hn t).2)).1 k

theorem signals_repeat {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    pulse n (t+n*2^n) = pulse n t ∧ rest n (t+n*2^n) = rest n t ∧
    old n (t+n*2^n) = old n t ∧ cin n (t+n*2^n) = cin n t := by
  have p (j : Nat) : pulse n (j+n*2^n) = pulse n j := by
    simp [pulse, ← Nat.dvd_add_iff_left (Nat.dvd_mul_right n (2^n))]
  have r := (frames (pulse n) (bit n) (carry n) (pulse_spec n)
    (fun j => (serial_eq hn j).1) (fun j => (serial_eq hn j).2)).2
  have x := inputs hn (old n) r
  refine ⟨p _, ?_, x t, carries (pulse n) (old n) (carry n) (pulse_spec n) x
    (fun j => (serial_eq hn j).2) t⟩
  rw [rest, rest, Nat.add_right_comm, p]

end Counter
