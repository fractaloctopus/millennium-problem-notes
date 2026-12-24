import Tail
import Mathlib.Analysis.Complex.ExponentialBounds
open Real
namespace WardShell

theorem logBracket (n k : ℕ) (hn : 0 < n)
    (a : 2^k ≤ n^128) (b : n^128 ≤ 2^(k+1)) :
    (k:ℝ)*693147/128000000 ≤ log n ∧ log n ≤ ((k:ℝ)+1)*693148/128000000 := by
  have la := Real.log_le_log (show 0 < (2:ℝ)^k by positivity)
    (show (2:ℝ)^k ≤ (n:ℝ)^128 by exact_mod_cast a)
  have lb := Real.log_le_log (show 0 < (n:ℝ)^128 by positivity)
    (show (n:ℝ)^128 ≤ (2:ℝ)^(k+1) by exact_mod_cast b)
  rw [Real.log_pow,Real.log_pow] at la lb
  rw [Nat.cast_succ k] at lb
  norm_num only [Nat.cast_ofNat] at la lb
  constructor
  · linarith [mul_le_mul_of_nonneg_left
      (show 693147/1000000 ≤ log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [mul_le_mul_of_nonneg_left
      (show log 2 ≤ 693148/1000000 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem addPrime (m k : ℕ) (l u a b : ℝ) (h : l ≤ thetaSum m ∧ thetaSum m ≤ u)
    (p : (m+1).Prime) (e : 2^k ≤ (m+1)^128) (f : (m+1)^128 ≤ 2^(k+1))
    (i : l + (k:ℝ)*693147/128000000 = a)
    (j : u + ((k:ℝ)+1)*693148/128000000 = b) :
    a ≤ thetaSum (m+1) ∧ thetaSum (m+1) ≤ b := by
  have bnds := logBracket _ k (Nat.succ_pos m) e f
  rw [thetaStep,show primeWeight (m+1) = log ((m+1:ℕ):ℝ) by simp [primeWeight,p],← i,← j]
  exact ⟨add_le_add h.1 bnds.1,add_le_add h.2 bnds.2⟩

theorem skipComposite (m : ℕ) (l u : ℝ) (h : l ≤ thetaSum m ∧ thetaSum m ≤ u)
    (p : ¬ (m+1).Prime) :
    l ≤ thetaSum (m+1) ∧ thetaSum (m+1) ≤ u := by
  rw [thetaStep, show primeWeight (m+1) = 0 by simp [primeWeight,p],add_zero]
  exact h

theorem stepBracket (m : ℕ) (l u a b : ℝ) (h : l ≤ thetaSum m ∧ thetaSum m ≤ u)
    (hm : 0 < m) (i : 2*(m:ℝ)*((m:ℝ)+1)*a ≤ l-m)
    (j : u-m ≤ 2*(m:ℝ)*((m:ℝ)+1)*b) :
    a ≤ stepH m ∧ stepH m ≤ b := by
  have p : 0 < 2*(m:ℝ)*((m:ℝ)+1) := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ p
    rw [stepMass m hm]
    linarith [h.1]
  · apply le_of_mul_le_mul_left _ p
    rw [stepMass m hm]
    linarith [h.2]
end WardShell
