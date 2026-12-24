import Descent
open Real
namespace WardShell

theorem midMagnitude (k x t : ℝ) (hk : 0 < k) (hx : 10000 ≤ x)
    (lo : 19*k ≤ 20*t) (hi : 20*t ≤ 21*k)
    (left : 2*t+1 ≤ x) (right : x ≤ 2*(t+log x)) :
    ((t-k)/(2*k*(k+1)))^2 < ((t+log x-x)/(2*x*(x+1)))^2 := by
  obtain ⟨l,u⟩ := largeLogs x hx
  have small : 100*log x ≤ x := by nlinarith
  have p : 0 < x := by linarith
  have b : |(t-k)/(2*k*(k+1))| < 1/(20*(k+1)) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*k*(k+1))]
    field_simp
    have s : |t-k| < k/10 := abs_lt.mpr ⟨by linarith,by linarith⟩
    linarith
  have c : 1/(20*(k+1)) ≤ -((t+log x-x)/(2*x*(x+1))) := by
    have a : x+1 ≤ 3*(k+1) := by linarith
    have d : x-t-log x ≥ x/3 := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left a p.le,
      mul_le_mul_of_nonneg_left d (show 0 ≤ k+1 by positivity)]
  have v := b.trans_le (c.trans (neg_le_abs _))
  simpa only [sq_abs] using pow_lt_pow_left₀ v (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
theorem bridgeNegative (a j : ℕ) (t : ℝ) (ha : 10001 ≤ a)
    (lo : 19*↑(a-1:ℕ) ≤ 20*t) (hi : 20*t ≤ 21*↑(a-1:ℕ))
    (left : 2*t+1 ≤ ↑(a+j:ℕ)) (right : ↑(a+j:ℕ) ≤ 2*(t+log ↑(a+j:ℕ))) :
    retainedScore a t j < 0 := by
  have p : (0:ℝ) < ↑(a-1:ℕ) := by exact_mod_cast (show 0 < a-1 by omega)
  have q : (10000:ℝ) ≤ ↑(a+j:ℕ) := by exact_mod_cast (show 10000 ≤ a+j by omega)
  have e : oldZero t (a-1)^2 < arrive t (a+j)^2 :=
    midMagnitude _ _ _ p q lo hi left right
  unfold retainedScore charge potential
  apply sub_neg.mpr
  exact lt_of_le_of_lt (sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (lt_of_lt_of_le e (le_add_of_nonneg_right (sq_nonneg _)))
end WardShell
