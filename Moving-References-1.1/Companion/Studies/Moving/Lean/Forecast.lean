import Retained
open Finset
namespace WardShell

noncomputable def nextD (k m : ℕ) (x : ℝ) :=
  ((m:ℝ)*drift k m + (x-1)/(2*((k:ℝ)+m+1))) / ((m:ℝ)+2)
noncomputable def nextH (k m : ℕ) (x : ℝ) :=
  (thetaSum (k+m)+x-((k:ℝ)+m+1))/(2*((k:ℝ)+m+1)*((k:ℝ)+m+2))
noncomputable def gain (d z : ℝ) := 2*z*(d-z)
def signal (k m : ℕ) (x : ℝ) : Prop :=
  block k m + gain (stepH (k+m)) (nextH k m x) < 0 ∧
  0 < control k m + ratioW k m * gain (drift k m) (nextD k m x)
def reversedAt (k m : ℕ) := block k m < 0 ∧ 0 < control k m

theorem predictD (k m : ℕ) :
    nextD k m (primeWeight (k+m+1)) = drift k (m+1) := by
  unfold nextD
  rw [← stepRec]
  field_simp
theorem predictH (k m : ℕ) :
    nextH k m (primeWeight (k+m+1)) = stepH (k+m+1) := by
  have t := stepMass (k+m+1) (by omega)
  rw [thetaStep] at t
  push_cast at t
  rw [show (k:ℝ)+m+1+1=k+m+2 by ring] at t
  unfold nextH
  rw [← t]
  field_simp
theorem exactBranch (k m : ℕ) :
    reversedAt k (m+1) ↔ signal k m (primeWeight (k+m+1)) := by
  have a : block k (m+1) = block k m + gain (stepH (k+m)) (stepH (k+m+1)) := by
    unfold block gain
    rw [sum_range_succ,stepCorrection]
    ring
  have b : control k (m+1) = control k m + ratioW k m * gain (drift k m) (drift k (m+1)) := by
    rw [controlStep]
    unfold gain
    ring
  unfold reversedAt signal
  rw [predictD,predictH,a,b]
theorem decideBefore (k m : ℕ) (p : Prop)
    (zero : signal k m 0 ↔ p) (log : signal k m (Real.log (↑(k+m+1:ℕ))) ↔ p) :
    reversedAt k (m+1) ↔ p := by
  rw [exactBranch]
  unfold primeWeight
  split
  · exact log
  · exact zero
theorem gainLimit (d z : ℝ) : gain d z ≤ d^2/2 := by
  unfold gain
  nlinarith [sq_nonneg (2*z-d)]
theorem noNext (k m : ℕ)
    (h : control k m + ratioW k m * (drift k m)^2/2 ≤ 0) :
    ¬ reversedAt k (m+1) := by
  rw [exactBranch]
  intro a
  have w : 0 ≤ ratioW k m := by unfold ratioW; positivity
  have u := mul_le_mul_of_nonneg_left (gainLimit (drift k m)
    (nextD k m (primeWeight (k+m+1)))) w
  linarith [a.2]
theorem frozenRule (m L : ℝ) (hm : 0 < m+1) :
    0 < -4 + (m+1)*gain (-1) (-1+2*L/(m+1)) ↔
    2*L^2 < (m+1)*(L-1) := by
  unfold gain
  field_simp
  constructor <;> intro h <;> nlinarith
end WardShell
