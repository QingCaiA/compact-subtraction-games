import Counter.SG
import Counter.Inverse

/-! Fixed padding for every larger cardinality. -/
namespace Counter

theorem gap (i : Nat) (hi : i < q) (e : live i = true) :
    live ((i+1)%q) = false := by
  have cert : ∀ j ∈ List.range q, live j = true → live ((j+1)%q) = false :=
    by decide +kernel
  exact cert i (List.mem_range.mpr hi) e

def padded : Nat → List Nat
  | 0 => base
  | k+1 => (q*(k+1)+1) :: padded k

theorem padded_spec (k : Nat) :
    (padded k).Nodup ∧ (padded k).length = 33+k ∧
    ∀ s ∈ padded k, 0 < s ∧ s < q*(k+1) := by
  induction k with
  | zero =>
    obtain ⟨nd,len,_,b⟩ := base_spec
    refine ⟨nd,len,fun s hs => ?_⟩
    have := b s hs
    unfold q
    omega
  | succ k ih =>
    obtain ⟨nd,len,b⟩ := ih
    rw [padded,List.nodup_cons,List.length_cons,len]
    refine ⟨⟨fun e => ?_,nd⟩,by omega,?_⟩
    · have := b _ e
      omega
    · intro s hs
      rcases List.mem_cons.mp hs with rfl|h
      · unfold q
        omega
      · have := b _ h
        unfold q at *
        omega

theorem unchanged {n : Nat} (hn : 2 ≤ n) (k : Nat) :
    Rules (extra n :: padded k) (pattern n) := by
  induction k with
  | zero => exact pattern_rules hn
  | succ k ih =>
    intro h
    constructor
    · intro e
      rintro ⟨j,s,hs,eq,f⟩
      rw [padded,List.mem_cons,List.mem_cons] at hs
      rcases hs with a|rfl|b
      · exact (ih h).mp e ⟨j,s,List.mem_cons.mpr (.inl a),eq,f⟩
      · have supp (u : Nat) (v : pattern n u = true) : live (u%q) = true :=
          (fields hn _).2.2.2.2.2.2 _ (Nat.mod_lt _ (by decide)) v
        have z := gap _ (Nat.mod_lt _ (by decide)) (supp j f)
        rw [show (j%q+1)%q = h%q by unfold q at *; omega,supp h e] at z
        contradiction
      · exact (ih h).mp e ⟨j,s,List.mem_cons.mpr (.inr b),eq,f⟩
    · intro e
      apply (ih h).mpr
      rintro ⟨j,s,hs,eq,f⟩
      apply e
      refine ⟨j,s,?_,eq,f⟩
      simp only [padded,List.mem_cons] at hs ⊢
      exact hs.imp_right Or.inr

theorem all_sizes (m : Nat) (hm : 34 ≤ m) :
    ∃ S : List Nat, S.Nodup ∧ S.length+1 = m ∧
    ∀ n : Nat, m-32 ≤ n →
      let M := 192*n-120
      let L := M :: S
      L.Nodup ∧ L.length = m ∧ M ∈ L ∧ (∀ s ∈ L, 0 < s ∧ s ≤ M) ∧
      Rules L (loss L) ∧ loss L = loss (moves n) ∧
      Exact (loss L) (192*n*2^n) := by
  let k := m-34
  obtain ⟨nd,len,b⟩ := padded_spec k
  refine ⟨padded k,nd,by omega,?_⟩
  intro n hn
  have hn' : 2 ≤ n := by omega
  have bound : q*(k+1) < extra n := by unfold extra q k offset; omega
  have pos : ∀ s ∈ extra n :: padded k, 0 < s ∧ s ≤ extra n := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | h
    · omega
    · have := b s h
      omega
  have play := plays (S:=extra n :: padded k) (fun s h => (pos s h).1)
  have eq := (unique (fun s h => (pos s h).1) play (unchanged hn' k)).trans
    (actual hn').symm
  refine ⟨List.nodup_cons.mpr ⟨fun h => ?_,nd⟩,by rw [List.length_cons,len]; omega,
    List.mem_cons_self,pos,play,eq,?_⟩
  · have := b (extra n) h
    omega
  · exact eq.symm ▸ outcome hn'

end Counter
