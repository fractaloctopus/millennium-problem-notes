import Uniform
open Real
namespace WardShell

theorem largeLogs (x : ℝ) (hx : 10000 ≤ x) :
    9 ≤ log x ∧ 100*log x^2 ≤ x := by
  have p : 0 < x := by linarith
  have l := Real.log_le_log (by norm_num : 0 < (2:ℝ)^13) (by linarith : (2:ℝ)^13 ≤ x)
  have u := Real.log_le_log (by norm_num : 0 < (100:ℝ)) (by norm_num : (100:ℝ) ≤ 2^7)
  rw [Real.log_pow] at l u
  norm_num at l u
  have lo : 9 ≤ log x := by linarith [Real.log_two_gt_d9]
  have s : 100 ≤ √x := by
    nlinarith [Real.sq_sqrt p.le,Real.sqrt_nonneg x]
  have t := Real.log_le_sub_one_of_pos (show 0 < √x/100 by positivity)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt p.le] at t
  have e : 10*log x ≤ √x := by linarith [Real.log_two_lt_d9]
  have v := pow_le_pow_left₀ (show 0 ≤ 10*log x by linarith) e 2
  exact ⟨lo,by nlinarith [Real.sq_sqrt p.le]⟩
theorem earlyProduct (x t L A V : ℝ)
    (l : 9 ≤ L) (u : 100*L^2 ≤ x) (v : x ≤ 2*t+1)
    (s : t+L ≤ x) (a : x-t-2*L+1/2 ≤ A)
    (b : x-2*t-2*L ≤ V) (c : V ≤ x-2*t-2*L+1) :
    A*V+L*(x-2*t-1) ≤ 0 := by
  have vv : V ≤ 0 := by linarith
  have ll : 0 ≤ L := by linarith
  by_cases h : 0 ≤ A
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos h vv)
      (mul_nonpos_of_nonneg_of_nonpos ll (by linarith))
  · have m := mul_le_mul_of_nonpos_right (show 1/2-L ≤ A by linarith) vv
    have z := mul_le_mul_of_nonneg_left (show x-2*t-1-V ≤ 2*L by linarith) ll
    nlinarith [show V ≤ 2*L-x by linarith]
theorem shapeEstimate (x t : ℝ) (hx : 10000 ≤ x)
    (v : x ≤ 2*t+1) (s : t+log x ≤ x) :
    (x+1-t-log (x+1)-(1+2/x)*log x) *
      (x-2*t-2*log x+x*(log (x+1)-log x)) +
      log x*(x-2*t-1)*((x+2)^2/(x*(x-1))) ≤ 0 := by
  obtain ⟨l,u⟩ := largeLogs x hx
  have p : 0 < x := by linarith
  have q : 0 < x-1 := by linarith
  have d := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [Real.log_div (by positivity) p.ne'] at d
  have m : x*(log (x+1)-log x) ≤ 1 := by
    have e := mul_le_mul_of_nonneg_left d p.le
    rw [mul_sub x ((x+1)/x),mul_div_cancel₀ _ p.ne'] at e
    linarith
  have i := (logIncrement x (by linarith)).1
  have r : 1 ≤ (x+2)^2/(x*(x-1)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have w : log x*(x-2*t-1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have f := mul_le_mul_of_nonpos_left r w
  rw [mul_one] at f
  apply le_trans (add_le_add (le_refl _) f)
  apply earlyProduct x t _ _ _ l u v s
  · field_simp
    nlinarith
  · linarith [mul_nonneg p.le (sub_nonneg.mpr i)]
  · linarith
end WardShell
