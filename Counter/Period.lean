import Counter.Rules

/-! Synchronizing any eventual period, one observable at a time. -/

namespace Counter

theorem restrictTail {α β : Type} {f : Nat → α} {w p : Nat}
    (hw : 0 < w) (h : Tail f (w*p)) (read : (Nat → α) → β) :
    Tail (fun t => read fun i => f (w*t+i)) p := by
  obtain ⟨N,H⟩ := h
  refine ⟨N,fun t ht => ?_⟩
  apply congrArg read
  funext i
  have hw' := Nat.le_mul_of_pos_left t hw
  rw [Nat.mul_add, Nat.add_right_comm]
  exact H _ (by omega)

theorem marker {f : Nat → Bool} {w d : Nat}
    (hw : 0 < w) (hm : ∀ t, f t = true ↔ w ∣ t) (h : Tail f d) :
    w ∣ d := by
  obtain ⟨N,H⟩ := h
  have hn : w ∣ w*N := Nat.dvd_mul_right w N
  have ht := H (w*N) (Nat.le_mul_of_pos_left N hw)
  have hh := (hm (w*N+d)).mp (ht.trans ((hm _).mpr hn))
  exact (Nat.dvd_add_iff_right hn).mpr hh

theorem wrap {f : Nat → Nat} {b p : Nat} (hb : 0 < b)
    (hv : ∀ t, f t = (t+1)%b) (h : Tail f p) : b ∣ p := by
  obtain ⟨N,H⟩ := h
  let t := b*(N+1)-1
  have hz := Nat.le_mul_of_pos_left (N+1) hb
  have ht : t+1 = b*(N+1) := by unfold t; omega
  have e := H t (by omega)
  rw [hv, hv, Nat.add_right_comm, ht, Nat.mul_mod_right,
      Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod] at e
  exact Nat.dvd_of_mod_eq_zero e


theorem pure_period {n : Nat} (hn : 2 ≤ n) (i : Nat) :
    pattern n (i+period n) = pattern n i := by
  have he : q*(i/q+n*2^n)+i%q = i+period n := by
    rw [Nat.mul_add,Nat.add_right_comm,Nat.div_add_mod,period,Nat.mul_assoc]
  obtain ⟨p,r,x,c⟩ := signals_repeat hn (i/q)
  rw [← he, at_col n _ _ (Nat.mod_lt _ (by decide))]
  change row _ _ _ = row n (i/q) (i%q)
  unfold row
  rw [p,r,x,c]

/-- A whole set of anchor columns distinguishes a row boundary. -/
theorem alignment {n d : Nat} (hn : 2 ≤ n) (h : Tail (pattern n) d) : q ∣ d := by
  obtain ⟨N,H⟩ := h
  apply Nat.dvd_of_mod_eq_zero
  apply rigid _ (Nat.mod_lt _ (by decide))
  intro a ha
  have ha' : ∀ i ∈ anchors, i < q := by decide
  have eq := H (q*N+a) (by unfold q; omega)
  rw [at_col _ _ _ (ha' a ha), (fields hn N).2.2.2.2.2.1 a ha] at eq
  have e := (fields hn ((q*N+a+d)/q)).2.2.2.2.2.2 _ (Nat.mod_lt _ (by decide)) eq
  rwa [show (q*N+a+d)%q = (d%q+a)%q by unfold q; omega] at e

theorem forced {n d f} (hn : 2 ≤ n) (hf : Rules (moves n) f) (h : Tail f d) :
    period n ∣ d := by
  have he := unique (positive hn) hf (pattern_rules hn)
  subst f
  have hq : 0 < q := by decide
  have hn' : 0 < n := by omega
  obtain ⟨s,rfl⟩ := alignment hn h
  have hs := restrictTail hq h (fun g => g startCol)
  have sync (t : Nat) : pattern n (q*t+startCol) = true ↔ n ∣ t := by
    rw [at_col _ _ _ (by decide), (fields hn t).1, pulse_spec]
  obtain ⟨r,rfl⟩ := marker hn' sync hs
  have hb := restrictTail hq h (fun g => g bitCol)
  have hw := restrictTail hn' hb (fun g => val (bits n g))
  have word (k : Nat) :
      val (bits n fun j => pattern n (q*(n*k+j)+bitCol)) = (k+1)%2^n := by
    have e (t : Nat) : pattern n (q*t+bitCol) = bit n t :=
      (at_col _ _ _ (by decide)).trans (fields hn t).2.2.2.1
    simp only [e]
    exact words hn _
  obtain ⟨k,hk⟩ := wrap (by exact Nat.pow_pos (by decide)) word hw
  exact ⟨k,by rw [hk]; simp only [period,Nat.mul_assoc]⟩

theorem exact_of_rules {n f} (hn : 2 ≤ n) (hf : Rules (moves n) f) :
    Exact f (period n) := by
  refine ⟨Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.pow_pos (by decide)),
    ?_,fun _ => forced hn hf⟩
  rw [unique (positive hn) hf (pattern_rules hn)]
  exact pure_period hn

theorem outcome {n : Nat} (hn : 2 ≤ n) :
    Exact (loss (moves n)) (period n) :=
  exact_of_rules hn (plays (positive hn))

theorem least {α : Type} {f : Nat → α} {p : Nat} (he : Exact f p) :
    Tail f p ∧ ∀ d, 0 < d → Tail f d → p ≤ d :=
  ⟨⟨0,fun i _ => he.2.1 i⟩,fun d hd ht => Nat.le_of_dvd hd (he.2.2 d ht)⟩

/-- The constants and the single varying move occur in the statement itself. -/
theorem exponential :
    ∃ S : List Nat, S.Nodup ∧ S.length = 33 ∧ 191 ∈ S ∧
      (∀ s ∈ S, 0 < s ∧ s ≤ 191) ∧
      ∀ n : Nat, 2 ≤ n →
        let M := 192*n-120
        let L := M :: S
        let p := 192*n*2^n
        L.Nodup ∧ L.length = 34 ∧ M ∈ L ∧ (∀ s ∈ L, 0 < s ∧ s ≤ M) ∧
        Rules L (loss L) ∧ loss L 0 = true ∧
        0 < p ∧ (∀ i, loss L (i+p) = loss L i) ∧
        (∀ d, (∃ N, ∀ i, N ≤ i → loss L (i+d) = loss L i) → p ∣ d) := by
  obtain ⟨nd,len,mem,bnd⟩ := base_spec
  refine ⟨base,nd,len,mem,bnd,?_⟩
  intro n hn
  obtain ⟨nd',len',mem',bnd'⟩ := move_spec hn
  have hr := plays (positive hn)
  have zero : loss (moves n) 0 = true := (hr 0).mpr (by
    rintro ⟨k,s,hs,he,_⟩
    have := positive hn s hs
    omega)
  exact ⟨nd',len',mem',bnd',hr,zero,outcome hn⟩

end Counter
