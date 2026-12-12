import Counter.Bounds
import Counter.Mex


/-! Sprague-Grundy projection and growth for the compact game. -/

namespace Counter

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def source (n s : Nat) := s ∈ moves n
def losses (n i : Nat) := loss (moves n) i = true

theorem sg_rules {S : List Nat} {g : Nat → Nat}
    (hg : PureGame.IsSG (fun s => s ∈ S) g) :
    Rules S (fun i => decide (g i = 0)) := by
  intro h
  rw [decide_eq_true_eq]
  constructor
  · rintro e ⟨k,s,hs,rfl,hk⟩
    have he := of_decide_eq_true hk
    apply (hg (k+s)).1 s hs (by omega)
    simpa only [Nat.add_sub_cancel] using he.trans e.symm
  · intro e
    apply Classical.byContradiction
    intro hne
    obtain ⟨s,hs,le,hz⟩ := (hg h).2 0 (Nat.pos_of_ne_zero hne)
    exact e ⟨h-s,s,hs,by omega,decide_eq_true hz⟩

theorem sg_divides {n g d} (hn : 2 ≤ n) (hg : PureGame.IsSG (source n) g)
    (ht : PureGame.Tail g d) : period n ∣ d := by
  obtain ⟨_,N,h⟩ := ht
  exact forced hn (sg_rules hg) ⟨N, fun i hi => by simp only [h i hi]⟩

theorem original_sg {n : Nat} (hn : 2 ≤ n) :
    ∃ g p, PureGame.IsSG (source n) g ∧ PureGame.Least g p ∧
      period n ∣ p ∧ period n ≤ p := by
  obtain ⟨g,hg,p,hl⟩ := sg_exists _ (positive hn)
  have hd := sg_divides hn hg hl.1
  exact ⟨g,p,hg,hl,hd,Nat.le_of_dvd hl.1.1 hd⟩

theorem joint_growth (C d N : Nat) :
    ∃ n, 2 ≤ n ∧ N ≤ extra n ∧
      (moves n).Nodup ∧ (moves n).length = 34 ∧
      extra n ∈ moves n ∧ (∀ s ∈ moves n, 0 < s ∧ s ≤ extra n) ∧
      Exact (loss (moves n)) (period n) ∧ C * extra n ^ d < period n ∧
      ∃ g p, PureGame.IsSG (source n) g ∧ PureGame.Least g p ∧ C * extra n ^ d < p := by
  obtain ⟨n,hn,hn',hx⟩ := growth C d N
  obtain ⟨nd,len,mem,bnd⟩ := move_spec hn
  obtain ⟨g,p,hg,hl,_,le⟩ := original_sg hn
  exact ⟨n,hn,hn',nd,len,mem,bnd,outcome hn,hx,g,p,hg,hl,Nat.lt_of_lt_of_le hx le⟩

end Counter
