import Counter.Prefix

/-! A proof-producing branch and packing bound. There is no assumption
    on the size or the largest move of the alternative representation. -/
namespace Counter.Inverse

def Hits (S : List Nat) (i : Nat) := ∃ s ∈ S, s ∈ options i

theorem necessary {S : List Nat} {f : Nat → Bool}
    (rules : Rules S f)
    (eq : ∀ i, i < 2100 → f i = loss (moves 2) i) :
    ∀ i ∈ rows, Hits S i := by
  have same (j : Nat) (lt : j < 2100) : f j = bitmap.testBit j :=
    (eq j lt).trans (bits_eq _ lt).symm
  intro i hi
  obtain ⟨lt,win,cover⟩ := demands i hi
  have h : Hit S f i := by
    apply Classical.byContradiction
    intro h
    have e := (rules i).mpr h
    rw [same _ lt,win] at e
    contradiction
  obtain ⟨k,s,hs,e,hk⟩ := h
  rw [same _ (by omega)] at hk
  refine ⟨s,hs,?_⟩
  have c := cover k (List.mem_range.mpr (by omega)) hk
  rw [show i-k=s by omega] at c
  rcases c with hb|ok
  · obtain ⟨a,ha,hb⟩ := (diff_ok _ _).mp hb
    have ha' := (List.mem_filter.mp ha).2
    have fa := (same a (bits_ok a ha').1).trans ha'
    have fb := (same (a+s) (bits_ok _ hb).1).trans hb
    exact False.elim ((rules _).mp fb ⟨a,s,hs,rfl,fa⟩)
  · exact ok

theorem pack {S : List Nat} {xs : List Nat}
    (sep : xs.Pairwise (fun i j => ∀ s ∈ options i, s ∉ options j))
    (hits : ∀ i ∈ xs, Hits S i) : xs.length ≤ S.length := by
  induction xs generalizing S with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨s,hs,h⟩ := hits i List.mem_cons_self
    obtain ⟨d,ds⟩ := List.pairwise_cons.mp sep
    have e : xs.length ≤ (S.erase s).length := by
      apply ih ds
      intro j hj
      obtain ⟨a,ha,h'⟩ := hits j (List.mem_cons_of_mem _ hj)
      have ne : a ≠ s := by rintro rfl; exact d j hj a h h'
      exact ⟨a,(List.mem_erase_of_ne ne).mpr ha,h'⟩
    rw [List.length_erase_of_mem hs] at e
    have := List.length_pos_of_mem hs
    rw [List.length_cons]
    omega

def freshRow (used : List Nat) (i : Nat) : Bool :=
  decide (i ∈ rows ∧ ∀ s ∈ used, s ∉ options i)

def check : Nat → List Nat → Bool
  | 0, _ => true
  | k+1, used =>
    let xs := plan used
    if xs.length = 1 then
      let i := xs.headD 0
      freshRow used i && (options i).all (fun s => check k (s::used))
    else
      decide (k+1 ≤ xs.length ∧
        xs.Pairwise (fun i j => ∀ s ∈ options i, s ∉ options j)) &&
        xs.all (freshRow used)

theorem sound (k : Nat) (used S : List Nat)
    (cert : check k used = true)
    (hits : ∀ i, freshRow used i = true → Hits S i) :
    k ≤ S.length := by
  induction k generalizing used S with
  | zero => omega
  | succ k ih =>
    rw [check] at cert
    dsimp only at cert
    split at cert
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cert
      obtain ⟨s,hs,ho⟩ := hits _ a
      have lb := ih (s::used) (S.erase s) (List.all_eq_true.mp b s ho) (by
        intro j hj
        simp only [freshRow,decide_eq_true_eq,List.forall_mem_cons] at hj
        obtain ⟨u,hu,h'⟩ := hits j (decide_eq_true (show j ∈ rows ∧ ∀ x ∈ used, x ∉ options j from ⟨hj.1,hj.2.2⟩))
        have ne : u ≠ s := by rintro rfl; exact hj.2.1 h'
        exact ⟨u,(List.mem_erase_of_ne ne).mpr hu,h'⟩)
      rw [List.length_erase_of_mem hs] at lb
      have := List.length_pos_of_mem hs
      omega
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp cert
      obtain ⟨le,sep⟩ := of_decide_eq_true a
      exact Nat.le_trans le (pack sep fun i hi => hits i (List.all_eq_true.mp b i hi))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem verified : check 34 [] = true := by decide +kernel

theorem lower {S : List Nat} {f : Nat → Bool}
    (rules : Rules S f) (eq : ∀ i, i < 2100 → f i = loss (moves 2) i) :
    34 ≤ S.length := by
  apply sound 34 [] S verified
  intro i hi
  exact necessary rules eq i (of_decide_eq_true hi).1

/-- A sharp inverse result for an initial segment, with arbitrary alternative moves. -/
theorem minimum :
    (moves 2).Nodup ∧ (moves 2).length = 34 ∧ (∀ s ∈ moves 2, 0 < s) ∧
    ∀ S : List Nat, S.Nodup → (∀ s ∈ S, 0 < s) →
      (∀ i, i < 2100 → loss S i = loss (moves 2) i) → 34 ≤ S.length :=
  ⟨(move_spec (n:=2) (by decide)).1, (move_spec (n:=2) (by decide)).2.1,
    positive (by decide), fun _ _ pos => lower (plays pos)⟩

end Counter.Inverse
