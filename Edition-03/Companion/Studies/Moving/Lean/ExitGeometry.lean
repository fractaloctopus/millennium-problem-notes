import Cover
open Real
namespace WardShell

def late (t x : ℝ) := 8 ≤ x ∧ 2*(t + log x) ≤ x

theorem logIncrement (x : ℝ) (hx : 8 ≤ x) :
    log x ≤ log (x+1) ∧ log (x+1) ≤ log x + 1/2 := by
  have p : 0 < x := by linarith
  have e := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [Real.log_div (by positivity) p.ne'] at e
  have q : (x+1)/x ≤ 3/2 := (div_le_iff₀ p).mpr (by linarith)
  exact ⟨Real.log_le_log p (by linarith),by linarith⟩
theorem logWindow (x : ℝ) (hx : 8 ≤ x) : 1 ≤ log x ∧ 3*log x ≤ x := by
  have p : 0 < x := by linarith
  have b := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (by linarith : (2:ℝ)^2 ≤ x)
  have e := Real.log_le_sub_one_of_pos (show 0 < x/2^2 by positivity)
  rw [Real.log_div p.ne' (by norm_num), Real.log_pow] at e
  rw [Real.log_pow] at b
  norm_num at b e
  constructor
  · linarith [Real.log_two_gt_d9]
  · linarith [Real.log_two_lt_d9]
theorem lateNext (x t : ℝ) (h : late t x) : late t (x+1) := by
  exact ⟨by linarith [h.1],by linarith [h.2,(logIncrement x h.1).2]⟩
theorem exitSigns (x t : ℝ) (h : late t x) :
    0 < (log x)/(2*x*(x+1)) ∧
    (t-(x-1))/(2*(x-1)*x) < (t-x)/(2*x*(x+1)) ∧
    (t+log x-x)/(2*x*(x+1)) ≤ (t+log (x+1)-(x+1))/(2*(x+1)*(x+2)) ∧
    (t+log (x+1)-(x+1))/(2*(x+1)*(x+2)) + log x/(2*x*(x+1)) ≤ 0 := by
  obtain ⟨l,u⟩ := logWindow x h.1
  obtain ⟨i,j⟩ := logIncrement x h.1
  have p : 0 < x := by linarith [h.1]
  have q : 0 < x-1 := by linarith [h.1]
  have w : 0 < log x := by linarith
  refine ⟨by positivity,?_,?_,?_⟩
  · field_simp
    linarith [h.2]
  · field_simp
    linarith [h.2,mul_le_mul_of_nonneg_left i p.le]
  · field_simp
    have v : (x+2)*log x ≤ x*(x/2) := by
      nlinarith [mul_le_mul_of_nonneg_left u (show 0 ≤ x+2 by positivity),
        mul_nonneg p.le (sub_nonneg.mpr h.1)]
    linarith [v,mul_le_mul_of_nonneg_left (show t+log (x+1)-(x+1) ≤ -(x/2) by
      linarith [h.2]) p.le]
theorem exitIdentity (o d z y : ℝ) :
    z^2+(z-o)^2-(d-o)^2-(y^2+(y-d)^2) =
    2*((-y-(z-d))*(y-z)+(z-d)*(d-o)) := by ring
end WardShell
