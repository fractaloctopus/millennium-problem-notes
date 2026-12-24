import Join
open Real Finset
namespace WardShell

theorem energyGap (j L d : ℝ) (hl : 9 ≤ L) (hj : 2*L ≤ j)
    (hd : j+1-L ≤ d) :
    (j:ℝ)*(11/10)^2 + (d-(j+1-L))^2 + (L-4/5)^2 < d^2 := by
  have a : 0 ≤ j-2*L := by linarith
  have b : 0 ≤ d-(j+1-L) := by linarith
  have c : 0 ≤ j+1-L := by linarith
  nlinarith [mul_nonneg b c, mul_nonneg a (show 0 ≤ j-2*L+2*L by linarith)]
theorem initialScale (k x t : ℝ) (hk : 10000 ≤ k) (h : k+1 ≤ x)
    (u : 20*t ≤ 21*k) (s : x ≤ t+log x) :
    |2*k*(k+1)*((t-x)/(2*x*(x+1)) - (t-(x-1))/(2*(x-1)*x))| ≤ 11/10 := by
  have p : 0 < x-1 := by linarith
  have y : 0 < x := by linarith
  have r : 0 < k := by linarith
  obtain ⟨l,b⟩ := largeLogs x (by linarith)
  have lo : 0 ≤ 2*t-x+1 := by nlinarith
  have up : 2*t-x+1 ≤ 11/10*(x-1) := by linarith
  have e : 2*k*(k+1)*((t-x)/(2*x*(x+1)) - (t-(x-1))/(2*(x-1)*x)) =
      -(k*(k+1)/(x*(x+1))*((2*t-x+1)/(x-1))) := by field_simp <;> ring
  rw [e,abs_neg,abs_of_nonneg (by positivity)]
  have v : k*(k+1)/(x*(x+1)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  exact (mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ (2*t-x+1)/(x-1))).trans
    (by rw [one_mul]; exact (div_le_iff₀ p).mpr up)
theorem endScale (k x t : ℝ) (hk : 10000 ≤ k) (h : k+1 ≤ x)
    (u : 20*t ≤ 21*k) (s : x ≤ t+log x) :
    |2*k*(k+1)*((t+log x-x)/(2*x*(x+1)) - (t-(x-1))/(2*(x-1)*x))| ≤ log x-4/5 := by
  have p : 0 < x-1 := by linarith
  have y : 0 < x := by linarith
  have r : 0 < k := by linarith
  obtain ⟨l,b⟩ := largeLogs x (by linarith)
  have v : k*(k+1)/(x*(x+1)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have c : 4/5 ≤ (2*t-x+1)/(x-1) := by
    apply (le_div_iff₀ p).mpr
    nlinarith
  have d : (2*t-x+1)/(x-1) ≤ 11/10 := (div_le_iff₀ p).mpr (by linarith)
  have e : 2*k*(k+1)*((t+log x-x)/(2*x*(x+1)) - (t-(x-1))/(2*(x-1)*x)) =
      k*(k+1)/(x*(x+1))*(log x-(2*t-x+1)/(x-1)) := by field_simp <;> ring
  have w : 0 ≤ log x-(2*t-x+1)/(x-1) := by linarith
  rw [e,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right v w).trans (by linarith)
end WardShell
