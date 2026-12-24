import RangeTest
namespace WardShell

noncomputable def lowTail (x : ℝ) :=
  1/x + 1/(2*x^2) + 1/(6*x^3) - 1/(30*x^5)
noncomputable def highTail (x : ℝ) := lowTail x + 1/(42*x^7)
noncomputable def poles (x t : ℝ) :=
  let a := (1-2*t)^2/16
  let c := (1+2*t)^2/16
  a/(x-1)^2 + t^2/x^2 + c/(x+1)^2 +
  ((1-2*t)/8-3*a)*(1/(x-1)-1/x) +
  (3*c-(1+2*t)/8)*(1/(x+1)-1/x)

theorem jumpSquare (x t : ℝ) (h : 1 < x) :
    ((t-x)/(2*x*(x+1)) - (t-(x-1))/(2*(x-1)*x))^2 =
      ((x-1-2*t)/(2*(x-1)*x*(x+1)))^2 := by
  have a : 0 < x-1 := by linarith
  have b : 0 < x := by linarith
  field_simp
  <;> ring
theorem decompose (x t : ℝ) (h : 1 < x) :
    ((x-1-2*t)/(2*(x-1)*x*(x+1)))^2 = poles x (t+1/2) := by
  have a : 0 < x-1 := by linarith
  have b : 0 < x := by linarith
  unfold poles
  dsimp only
  field_simp
  <;> ring
theorem lowDiff (x : ℝ) (h : 0 < x) :
    lowTail x - lowTail (x+1) ≤ 1/x^2 := by
  have e : 1/x^2 - (lowTail x - lowTail (x+1)) =
      (14+70*x+70*x^2)/(420*x^5*(x+1)^5) := by
    unfold lowTail
    field_simp
    <;> ring
  exact sub_nonneg.mp (by rw [e]; positivity)
theorem highDiff (x : ℝ) (h : 0 < x) :
    1/x^2 ≤ highTail x - highTail (x+1) := by
  have e : highTail x - highTail (x+1) - 1/x^2 =
      (10+70*x+196*x^2+252*x^3+126*x^4)/(420*x^7*(x+1)^7) := by
    unfold highTail lowTail
    field_simp
    <;> ring
  exact sub_nonneg.mp (by rw [e]; positivity)
end WardShell
