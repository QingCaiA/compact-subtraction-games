import Counter.Layout

/-! Relate the finite table to every natural heap, including the boundary. -/
namespace Counter

def row (n t : Nat) := showRow (pulse n t) (rest n t) (old n t) (cin n t)
def pattern (n h : Nat) := row n (h/q) (h%q)
def readAt (n t d j : Nat) := lag (fun u => row n u j) d t

theorem at_col (n t i : Nat) (hi : i < q) :
    pattern n (q*t+i) = row n t i := by
  unfold pattern
  rw [show (q*t+i)/q = t by unfold q at *; omega,
    show (q*t+i)%q = i by unfold q at *; omega]

theorem fields {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    row n t startCol = pulse n t ∧ row n t echoCol = pulse n t ∧
    row n t restCol = rest n t ∧ row n t bitCol = bit n t ∧
    row n t carryCol = carry n t ∧
    (∀ i ∈ anchors, row n t i = true) ∧
    (∀ i, i < q → row n t i = true → live i = true) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := row_spec (pulse n t) (rest n t) (old n t) (cin n t)
  exact ⟨a,b,c,d.trans (serial_eq hn t).1.symm,e.trans (serial_eq hn t).2.symm,
    f,fun i hi => g i (List.mem_range.mpr hi)⟩

def OptionLoss (n h s : Nat) := ∃ k, k+s=h ∧ pattern n k = true

theorem land {n t d i j s : Nat} (hj : j < q) (eq : s+j = q*d+i) :
    OptionLoss n (q*t+i) s ↔ readAt n t d j = true := by
  unfold readAt lag
  constructor
  · rintro ⟨k,e,h⟩
    have le : d ≤ t := by unfold q at *; omega
    simp only [ite_eq_left le]
    rw [← at_col n _ _ hj, show q*(t-d)+j = k by unfold q at *; omega]
    exact h
  · split
    · intro e
      exact ⟨q*(t-d)+j, by unfold q at *; omega, (at_col _ _ _ hj).trans e⟩
    · simp

/-- The lower bound produces a legal losing option. The upper bound
    catches every legal losing option. -/
def Bracket (test : Bool → Bool) (P : Prop) :=
  (test false = true → P) ∧ (P → test true = true)

theorem prev_ok {n : Nat} (hn : 2 ≤ n) (t j : Nat) (hj : j < q) :
    Bracket (fun u => prev u (decide (1 ≤ t)) (pulse n t) (lag (carry n) 1 t) j)
      (readAt n t 1 j = true) := by
  unfold Bracket prev readAt
  by_cases ht : 1 ≤ t
  · obtain ⟨_,_,r,_,c,a,l⟩ := fields hn (t-1)
    rw [pulse_eq n t]
    simp only [lag, ht, ↓reduceIte, decide_true, Bool.true_and, Bool.not_not]
    by_cases jr : j = restCol
    · subst j
      simp [r]
    by_cases jc : j = carryCol
    · subst j
      simp [jr,c]
    simp [jr,jc]
    exact ⟨a j,l j hj⟩
  · simp [ht,lag]

theorem far_ok {n : Nat} (hn : 2 ≤ n) (t d j port : Nat) (hj : j < q)
    (v : Bool) (e : readAt n t d port = v) :
    Bracket (fun u => distant u port v j) (readAt n t d j = true) := by
  by_cases h : j = port
  · subst j
    simp [Bracket,distant,e]
  simp [Bracket,distant,h]
  unfold readAt lag
  split
  · exact (fields hn _).2.2.2.2.2.2 j hj
  · simp

theorem short_ok {n : Nat} (hn : 2 ≤ n) (t i : Nat) (hi : i < q)
    (s : Nat) (hs : s ∈ base) :
    Bracket (fun u => shortInput (pulse n t) (rest n t) (old n t)
      (lag (carry n) 1 t) (decide (1 ≤ t)) u i s)
      (OptionLoss n (q*t+i) s) := by
  have bound := base_spec.2.2.2 s hs
  by_cases h : s ≤ i
  · rw [land (j:=i-s) (d:=0) (by omega) (by omega)]
    simp [Bracket, shortInput, h, readAt, lag, row, cin]
  · have hj : q+i-s < q := by unfold q at *; omega
    rw [land (d:=1) hj (by unfold q at *; omega)]
    simp only [shortInput, h, ↓reduceIte]
    exact prev_ok hn t _ hj

theorem long_ok {n : Nat} (hn : 2 ≤ n) (t i : Nat) (hi : i < q) :
    Bracket (fun u => longInput (rest n t) (old n t) u i)
      (OptionLoss n (q*t+i) (extra n)) := by
  by_cases h : i+offset < q
  · rw [land (d:=n) h (by unfold extra q offset; omega)]
    simp only [longInput, h, ↓reduceIte]
    refine far_ok hn _ _ _ _ h _ ?_
    have eq : (fun u => row n u bitCol) = bit n :=
      funext (fun u => (fields hn u).2.2.2.1)
    rw [readAt, eq]
    rfl
  · have hj : i+offset-q < q := by unfold q offset at *; omega
    rw [land (d:=n-1) hj (by unfold extra q offset at *; omega)]
    simp only [longInput, h, ↓reduceIte]
    refine far_ok hn _ _ _ _ hj _ ?_
    have eq : (fun u => row n u echoCol) = pulse n :=
      funext (fun u => (fields hn u).2.1)
    rw [readAt, eq, rest_eq hn, Bool.not_not]

set_option maxRecDepth 10000 in
theorem all_options {n : Nat} (hn : 2 ≤ n) (t i : Nat) (hi : i < q) :
    Hit (moves n) (pattern n) (q*t+i) ↔ (!row n t i) = true := by
  have init : decide (1 ≤ t) = false →
      pulse n t = true ∧ rest n t = true ∧ old n t = false ∧ lag (carry n) 1 t = false := by
    intro ht
    have hz : t = 0 := by simp at ht; omega
    subst t
    have p : pulse n 0 = true := (pulse_spec _ _).mpr (Nat.dvd_zero _)
    exact ⟨p, spaced hn _ p, by simp [old,lag,show ¬ n ≤ 0 by omega],rfl⟩
  have test (u : Bool) := table _ _ (old n t) _ _ u (spaced hn t) init i hi
  have ll := long_ok hn t i hi
  constructor
  · rintro ⟨k,s,hs,e,f⟩
    unfold row cin
    rw [← test true, blocked, Bool.or_eq_true, List.any_eq_true]
    rcases List.mem_cons.mp hs with rfl|hs
    · exact .inl (ll.2 ⟨k,e,f⟩)
    · exact .inr ⟨s,hs,(short_ok hn t i hi s hs).2 ⟨k,e,f⟩⟩
  · intro h
    rw [row, cin, ← test false, blocked, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h|⟨s,hs,h⟩
    · obtain ⟨k,e,f⟩ := ll.1 h
      exact ⟨k,_,List.mem_cons_self,e,f⟩
    · obtain ⟨k,e,f⟩ := (short_ok hn t i hi s hs).1 h
      exact ⟨k,s,List.mem_cons_of_mem _ hs,e,f⟩

theorem pattern_rules {n : Nat} (hn : 2 ≤ n) : Rules (moves n) (pattern n) := by
  intro h
  have hi : h%q < q := Nat.mod_lt _ (by decide)
  have a := all_options hn (h/q) (h%q) hi
  rw [Nat.div_add_mod] at a
  rw [a, pattern]
  simp

theorem actual {n : Nat} (hn : 2 ≤ n) :
    loss (moves n) = pattern n :=
  unique (positive hn) (plays (positive hn)) (pattern_rules hn)

end Counter
