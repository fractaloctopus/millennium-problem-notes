import PrimeDifference
open Finset
namespace WardShell
noncomputable def pastMean (n : ℕ) := (∑ j ∈ range n, readingP j)/(n:ℝ)
noncomputable def thetaSum (n : ℕ) := ∑ j ∈ range n, primeWeight (j+1)

theorem historyMass (n : ℕ) :
    2*((n:ℝ)*readingP n - ∑ j ∈ range n, readingP j) = thetaSum n - n := by
  induction n with
  | zero => simp [thetaSum]
  | succ n ih =>
    have e : 2*((n:ℝ)+1)*((primeWeight (n+1)-1)/(2*((n:ℝ)+1))) = primeWeight (n+1)-1 :=
      mul_div_cancel₀ _ (by positivity)
    unfold thetaSum at *
    rw [sum_range_succ, sum_range_succ, readingStep, Nat.cast_succ]
    linear_combination ih + e

theorem centerMass (n : ℕ) (h : 0 < n) :
    2*(n:ℝ)*(readingP n - pastMean n) = thetaSum n - n := by
  rw [← historyMass]
  unfold pastMean
  have hn : (n:ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

theorem frozenBalance (n : ℕ) (h : 0 < n) :
    2*(n:ℝ)*(secondP (fun j => (readingP j - pastMean n)^2 / 2) n - costP readingP n) =
      (thetaSum n - n) * secondP readingP n := by
  have b := discreteBalance (fun j => readingP j - pastMean n) n
  rw [← centerMass n h]
  unfold secondP costP at *
  linear_combination 2*(n:ℝ)*b

theorem primeCentered (n : ℕ) (h : 3 ≤ n) (hp : n.Prime) :
    costP readingP n < secondP (fun j => (readingP j - pastMean n)^2 / 2) n ↔
      thetaSum n < n := by
  have pos : 0 < 2*(n:ℝ) := by
    have : 0 < n := by omega
    positivity
  have neg := (readingCurvature n h).1 hp
  rw [← sub_pos, ← mul_pos_iff_of_pos_left pos, frozenBalance n (by omega)]
  constructor
  · intro ht
    by_contra! k
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr k) neg.le)) ht
  · exact fun k => mul_pos_of_neg_of_neg (sub_neg.mpr k) neg
end WardShell
