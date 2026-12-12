import PureGame.Basic

/-!
Existence and ultimate periodicity of the Sprague–Grundy sequence,
proved directly for arbitrary finite positive subtraction lists.
-/

namespace Counter

private theorem least_nat {P : Nat → Prop} (ex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i, hi⟩ := ex
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, P j ∧ j < i
    · obtain ⟨j, hj, hji⟩ := h
      exact ih j hji hj
    · exact ⟨i, hi, fun j hj => Nat.le_of_not_lt (fun hji => h ⟨j, hj, hji⟩)⟩

private theorem has_mex (L : List Nat) :
    ∃ v, v ∉ L ∧ (∀ w, w < v → w ∈ L) ∧ v ≤ L.length := by
  have ex : ∃ v, v ∉ L := by
    apply Classical.byContradiction
    intro hf
    have hs : List.range (L.length+1) ⊆ L := by
      intro v _
      exact Classical.byContradiction fun h => hf ⟨v, h⟩
    have ht := List.nodup_range.length_le_of_subset hs
    rw [List.length_range] at ht
    omega
  obtain ⟨v, hv, hmin⟩ := least_nat ex
  have hw : ∀ w, w < v → w ∈ L :=
    fun w h => Classical.byContradiction (fun hn => Nat.not_le_of_lt h (hmin w hn))
  have hs : List.range v ⊆ L := fun {w} h => hw w (List.mem_range.mp h)
  have ht := List.nodup_range.length_le_of_subset hs
  rw [List.length_range] at ht
  exact ⟨v, hv, hw, ht⟩

private noncomputable def value (S : List Nat) (n : Nat) : Nat :=
  Classical.choose (has_mex (S.filterMap fun s =>
    if _h : 0 < s ∧ s ≤ n then some (value S (n-s)) else none))
termination_by n
decreasing_by all_goals omega

private theorem value_spec (S : List Nat) (hp : ∀ s ∈ S, 0 < s) :
    PureGame.IsSG (fun s => s ∈ S) (value S) ∧ ∀ n, value S n ≤ S.length := by
  have spec (n : Nat) :
      (∀ s, s ∈ S → s ≤ n → value S (n-s) ≠ value S n) ∧
      (∀ v, v < value S n → ∃ s, s ∈ S ∧ s ≤ n ∧ value S (n-s) = v) ∧
      value S n ≤ S.length := by
    let f := fun s => if 0 < s ∧ s ≤ n then some (value S (n-s)) else none
    have hme : value S n = Classical.choose (has_mex (S.filterMap f)) := by
      rw [value]
    have h := Classical.choose_spec (has_mex (S.filterMap f))
    rw [← hme] at h
    refine ⟨?_, ?_, Nat.le_trans h.2.2 (List.length_filterMap_le f S)⟩
    · intro s hs hl eq
      apply h.1
      exact List.mem_filterMap.mpr ⟨s, hs, by simp [f, hp s hs, hl, eq]⟩
    · intro v hv
      obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp (h.2.1 v hv)
      by_cases hl : s ≤ n
      · exact ⟨s, hs, hl, by simpa [f, hp s hs, hl] using he⟩
      · simp [f, hl] at he
  exact ⟨fun n => ⟨(spec n).1, (spec n).2.1⟩, fun n => (spec n).2.2⟩

private def words (K : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (List.range (K+1)).flatMap fun x => (words K m).map (x :: ·)

private theorem words_mem {K : Nat} {L : List Nat} (h : ∀ x ∈ L, x ≤ K) :
    L ∈ words K L.length := by
  induction L with
  | nil => simp [words]
  | cons x xs ih =>
    rw [List.length_cons, words]
    refine List.mem_flatMap.mpr ⟨x, List.mem_range.mpr (Nat.lt_succ_of_le (h x (by simp))), ?_⟩
    exact List.mem_map.mpr ⟨xs, ih (fun y hy => h y (by simp [hy])), rfl⟩

private theorem repeat_word {α : Type} (L : List α) (w : Nat → α)
    (hw : ∀ i, w i ∈ L) : ∃ i j, i < j ∧ w i = w j := by
  apply Classical.byContradiction
  intro hf
  have nd : ((List.range (L.length+1)).map w).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    intro i j _ _ hne he
    rcases Nat.lt_trichotomy i j with h|h|h
    · exact hf ⟨i, j, h, he⟩
    · exact hne h
    · exact hf ⟨j, i, h, he.symm⟩
  have hs : ((List.range (L.length+1)).map w) ⊆ L := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hw i
  have ht := nd.length_le_of_subset hs
  rw [List.length_map, List.length_range] at ht
  omega

private theorem windows {g : Nat → Nat} {K : Nat} (hg : ∀ n, g n ≤ K) (m : Nat) :
    ∃ i j, i < j ∧ ∀ k, k < m → g (i+k) = g (j+k) := by
  let w := fun i => (List.range m).map (fun k => g (i+k))
  have hw : ∀ i, w i ∈ words K m := by
    intro i
    have h : ∀ x ∈ w i, x ≤ K := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      exact hg _
    simpa [w] using words_mem h
  obtain ⟨i, j, hij, e⟩ := repeat_word (words K m) w hw
  exact ⟨i, j, hij, fun k hk => List.map_inj_left.mp e k (List.mem_range.mpr hk)⟩

private theorem bounded_steps (S : List Nat) : ∃ m, ∀ s ∈ S, s ≤ m := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons s S ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m+s, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · exact Nat.le_trans (hm x hx) (Nat.le_add_right _ _)

/-- The mex sequence exists and has a least positive eventual period,
including when the move list is empty or has repeated entries. -/
theorem sg_exists (S : List Nat) (hp : ∀ s ∈ S, 0 < s) :
    ∃ g, PureGame.IsSG (fun s => s ∈ S) g ∧ ∃ p, PureGame.Least g p := by
  let g := value S
  have hs : PureGame.IsSG (fun s => s ∈ S) g := (value_spec S hp).1
  obtain ⟨m, hm⟩ := bounded_steps S
  obtain ⟨i, j, hij, he⟩ := windows (g := g) (value_spec S hp).2 m
  have all (k : Nat) : g (i+k) = g (j+k) := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases hl : k < m
      · exact he k hl
      have step (s : Nat) (h : s ∈ S) : g (i+k-s) = g (j+k-s) := by
        have := hp s h
        have := hm s h
        rw [show i+k-s = i+(k-s) by omega, show j+k-s = j+(k-s) by omega]
        exact ih _ (by omega)
      rcases Nat.lt_trichotomy (g (i+k)) (g (j+k)) with h|h|h
      · obtain ⟨s, hS, _, e⟩ := (hs (j+k)).2 _ h
        have := hm s hS
        exact False.elim ((hs (i+k)).1 s hS (by omega) ((step s hS).trans e))
      · exact h
      · obtain ⟨s, hS, _, e⟩ := (hs (i+k)).2 _ h
        have := hm s hS
        exact False.elim ((hs (j+k)).1 s hS (by omega) ((step s hS).symm.trans e))
  have htail : PureGame.Tail g (j-i) := by
    refine ⟨by omega, i, ?_⟩
    intro n hn
    have h := (all (n-i)).symm
    rwa [show j+(n-i) = n+(j-i) by omega, show i+(n-i) = n by omega] at h
  exact ⟨g, hs, least_nat (P := PureGame.Tail g) ⟨j-i, htail⟩⟩

end Counter
