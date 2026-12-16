import Mathlib.Tactic.Ring

/- 015. Frequency indices only. No Fourier identity or motion claim is assumed here. -/
namespace FactorHarmonics015

def Pair (n k i j : ℕ) : Prop := 1 ≤ i ∧ i < j ∧ j ≤ n ∧ i + j = k

theorem onset (m n : ℕ) (hm : 1 ≤ m) :
    (∃ i j : ℕ, Pair n (2*m+1) i j) ↔ m+1 ≤ n := by
  constructor
  · rintro ⟨i,j,h⟩
    unfold Pair at h
    omega
  · intro hn
    exact ⟨m,m+1,by unfold Pair; omega⟩

theorem unique_edge (m i j : ℕ) (_hm : 1 ≤ m) (h : Pair (m+1) (2*m+1) i j) :
    i = m ∧ j = m+1 := by
  unfold Pair at h
  omega

theorem edge_denominator (m : ℕ) :
    4*m*(m+1)+1 = (2*m+1)^2 := by
  ring

theorem no_difference (n k i j : ℕ) (hk : n < k) (_hij : i < j) (hj : j ≤ n) :
    j-i ≠ k := by
  omega

theorem no_self (i m : ℕ) : i+i ≠ 2*m+1 := by
  omega

theorem pair_count (m n i j : ℕ) (_hm : 1 ≤ m) (hl : m+1 ≤ n) (hu : n ≤ 2*m) :
    Pair n (2*m+1) i j ↔ 2*m+1-n ≤ i ∧ i ≤ m ∧ j = 2*m+1-i := by
  unfold Pair
  omega

def count (n k : ℕ) : ℕ :=
  ((List.range n).filter fun i => decide (1 ≤ i ∧ i < k-i ∧ k-i ≤ n ∧ i + (k-i) = k)).length

theorem requested_counts :
    count 9 11 = 4 ∧ count 9 13 = 3 ∧ count 9 15 = 2 ∧ count 9 17 = 1 ∧
    count 9 19 = 0 ∧ count 10 19 = 1 := by
  decide

end FactorHarmonics015
