import Units
open Real
namespace WardShell

theorem cubeLog (x : ℝ) (hx : 10000 ≤ x) : 10*(log x)^3 ≤ x := by
  have l := (largeLogs x hx).1
  have p : 0 < log x := by linarith
  have h := Real.log_le_log (by norm_num : (0:ℝ)<10^3) (by norm_num : (10:ℝ)^3 ≤ 2^10)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  by_contra! bad
  have e := Real.log_le_log (by linarith : 0 < x) bad.le
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at e
  have d := Real.log_le_sub_one_of_pos (show 0 < log x / 10 by positivity)
  rw [Real.log_div p.ne' (by norm_num)] at d
  norm_num at e
  linarith [Real.log_two_lt_d9]

theorem unitFalls (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) :
    unitM a (j+1) ≤ unitM a j :=
  mul_le_mul_of_nonneg_left (magFalls a j ha hj) (by positivity)
theorem prefixMin (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) : -4 < unitB a j := by
  have e : unitB a 1 ≤ unitB a j :=
    mul_le_mul_of_nonneg_left (baseRises a j ha hj) (by positivity)
  rw [(scaledValues a ha).2] at e
  exact lt_of_lt_of_le ((lt_div_iff₀ (by positivity)).mpr (by linarith)) e
theorem simpleCap (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) :
    unitB a j ≤ unitB a 1 + 2*((j:ℝ)+1)*(1-unitM a j) := by
  induction j,hj using Nat.le_induction with
  | base => simp [(scaledValues a ha).1]
  | succ j hj ih =>
    have u := (unitSandwich a j ha hj).2.1
    have w : 2*a*(((j:ℝ)+2)/(a+(j:ℝ)+1)) ≤ 2*((j:ℝ)+2) := by
      field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have r := mul_le_mul_of_nonneg_left (unitSandwich a (j+1) ha (by omega)).2.1
      (show 0 ≤ 2*a*(((j:ℝ)+2)/(a+(j:ℝ)+1)) by positivity)
    rw [mul_one] at r
    have v := mul_le_mul_of_nonneg_right (r.trans w) (sub_nonneg.mpr (unitFalls a j ha hj))
    rw [unitStep a j,Nat.cast_succ]
    linarith only [ih,u,v]
theorem prefixMax (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) :
    unitB a j ≤ -4+(4+2*(j:ℝ)*(j+1))/a := by
  have b := simpleCap a j ha hj
  have l := (unitSandwich a j ha hj).1
  have p : 1-unitM a j ≤ (j:ℝ)/a := by
    apply le_trans (sub_le_sub_left l 1)
    field_simp
    nlinarith
  rw [(scaledValues a ha).2] at b
  apply le_trans (b.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left p (by positivity))))
  field_simp
  linarith
theorem longGain (a p r : ℕ) (ha : 0 < a) (hp : 1 ≤ p)
    (lb : a ≤ 10*p) (pr : p ≤ r) (hr : 2*r ≤ a) :
    unitB a p + ((a:ℝ)/10)*(unitM a p-unitM a r) ≤ unitB a r := by
  induction r,pr using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have u : 2*((j:ℝ)+1) ≤ a := by exact_mod_cast hr
    have v : (a:ℝ) ≤ 10*j := by exact_mod_cast (show a ≤ 10*j by omega)
    have w : 1/12 ≤ ((j:ℝ)+2)/(a+(j:ℝ)+1) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have m : 2/3 ≤ unitM a (j+1) := by
      apply le_trans _ (unitSandwich a (j+1) ha (by omega)).1
      apply (le_div_iff₀ (by positivity)).mpr
      push_cast
      linarith
    have b := mul_le_mul (mul_le_mul_of_nonneg_left w (show 0 ≤ 2*(a:ℝ) by positivity))
      m (by norm_num) (by positivity)
    have c : (a:ℝ)/10 ≤ 2*a*(((j:ℝ)+2)/(a+(j:ℝ)+1))*unitM a (j+1) :=
      le_trans (by linarith [Nat.cast_nonneg (α := ℝ) a]) b
    rw [unitStep a j]
    linarith only [ih (by omega),mul_le_mul_of_nonneg_right c (sub_nonneg.mpr (unitFalls a j ha (by omega)))]
end WardShell
