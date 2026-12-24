import Delay
open Real
namespace WardShell

theorem windowProduct (a j L : ℝ) (ha : 10001 ≤ a) (hj : 0 ≤ j) (hl : 9 ≤ L)
    (size : 100*L^2 ≤ a+j) (c : 10*L^3 ≤ a+j)
    (on : 2*L+9/10 ≤ j) (stop : 2*j ≤ a) :
    1 < (a/(a+j+1))^2 * (L*(a/(a+j+1)-2*L/(j+2))) := by
  have p : 0 < a := by linarith
  have q : 0 < L := by linarith
  let r := a/(a+j+1)
  have useBound (b d : ℝ) (hb : 0 ≤ b) (br : b ≤ r)
      (gd : d ≤ L*(r-2*L/(j+2))) (hd : 0 ≤ d) (bd : 1 < b^2*d) :
      1 < r^2*(L*(r-2*L/(j+2))) :=
    bd.trans_le (mul_le_mul (pow_le_pow_left₀ hb br 2) gd hd (sq_nonneg _))
  by_cases early : j ≤ 4*L
  · have br : 99/100 ≤ r := by
      unfold r
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    have loss : L*(1-r) ≤ 1/20 := by
      unfold r
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg L)]
    have t : 6/5 ≤ L*(1-2*L/(j+2)) := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr on) (show 0 ≤ 5*L-6 by linarith)]
    exact useBound _ (23/20) (by norm_num) br (by linarith) (by norm_num) (by norm_num)
  by_cases mid : 4*j ≤ a
  · have br : 79/100 ≤ r := by
      unfold r
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    have t : 2*L/(j+2) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have e := mul_le_mul hl (show 29/100 ≤ r-2*L/(j+2) by linarith) (by norm_num) q.le
    exact useBound _ (9*(29/100)) (by norm_num) br e (by norm_num) (by norm_num)
  · have br : 65/100 ≤ r := by
      unfold r
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    have t : 2*L/(j+2) ≤ 2/100 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have e := mul_le_mul hl (show 63/100 ≤ r-2*L/(j+2) by linarith) (by norm_num) q.le
    exact useBound _ (9*(63/100)) (by norm_num) br e (by norm_num) (by norm_num)
theorem gainEnough (a j L u v : ℝ) (ha : 10001 ≤ a) (hj : 0 ≤ j) (hl : 9 ≤ L)
    (size : 100*L^2 ≤ a+j) (c : 10*L^3 ≤ a+j)
    (on : 2*L+9/10 ≤ j) (stop : 2*j ≤ a)
    (hu : a/(a+j) ≤ u) (vl : 2*(a/(a+j))*L ≤ v) (vu : v ≤ 2*L) :
    4 < 2*(a/(a+j+1))*v*(u-v/(j+2)) := by
  have p : 0 < a := by linarith
  have q : 0 < L := by linarith
  let r := a/(a+j+1)
  have rp : 0 < r := by unfold r; positivity
  have rh : r ≤ a/(a+j) := div_le_div_of_nonneg_left p.le (by positivity) (by linarith)
  have vb : 2*r*L ≤ v := le_trans (by nlinarith [mul_le_mul_of_nonneg_right rh q.le]) vl
  have u0 : 0 ≤ r-2*L/(j+2) := by
    by_contra! bad
    have w := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (mul_nonpos_of_nonneg_of_nonpos q.le bad.le)
    exact (not_lt_of_ge w) (lt_trans zero_lt_one (windowProduct a j L ha hj hl size c on stop))
  have e := mul_le_mul (mul_le_mul_of_nonneg_left vb (show 0 ≤ 2*r by positivity))
    (sub_le_sub (rh.trans hu) (div_le_div_of_nonneg_right vu (by positivity))) u0
    (show 0 ≤ 2*r*v from mul_nonneg (by positivity) (le_trans (by positivity) vb))
  apply lt_of_lt_of_le _ e
  have g : 1 < r^2*(L*(r-2*L/(j+2))) := windowProduct a j L ha hj hl size c on stop
  linarith only [g]
end WardShell
