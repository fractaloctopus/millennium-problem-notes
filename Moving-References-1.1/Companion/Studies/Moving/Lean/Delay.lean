import Prefix
open Real
namespace WardShell

theorem scaleSpeed (a j : ℕ) (ha : 10001 ≤ a) (hj : 1 ≤ j) :
    2*((a:ℝ)/(a+j:ℝ))*log (a+j:ℝ) ≤ speed a j ∧ speed a j ≤ 2*log (a+j:ℝ) := by
  have p : 10000 ≤ (a:ℝ)+j := by exact_mod_cast (show 10000 ≤ a+j by omega)
  have l := (largeLogs _ p).1
  have u := unitSandwich a j (by omega) hj
  have q : (a:ℝ)/(a+j:ℝ) ≤ 1 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
  unfold speed
  constructor
  · linarith [u.1]
  · linarith [u.2.1,mul_le_mul_of_nonneg_right q (show 0 ≤ log (a+j:ℝ)-1 by linarith)]
theorem shortGain (a j L u v : ℝ) (ha : 10001 ≤ a) (hj : 0 ≤ j) (hl : 9 ≤ L)
    (h : j ≤ 2*L) (hu : u ≤ 1)
    (vl : 2*(a/(a+j))*L ≤ v) (vu : v ≤ 2*L) :
    2*(a/(a+j+1))*v*(u-v/(j+2)) ≤ 4*L*(1/(L+1)+j/a) := by
  have p : 0 < a := by linarith
  have q : 0 < L := by linarith
  have w : 0 ≤ v := le_trans (by positivity) vl
  have t : v/(j+2) ≥ (a/(a+j))*(L/(L+1)) := by
    calc
      _ ≥ (2*(a/(a+j))*L)/(2*L+2) :=
        le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < j+2) (by linarith)) (div_le_div_of_nonneg_right vl (by positivity))
      _ = _ := by field_simp <;> ring
  have b : u-v/(j+2) ≤ 1/(L+1)+j/a := by
    have r : 1-(a/(a+j))*(L/(L+1)) ≤ 1/(L+1)+j/a := by
      field_simp
      nlinarith [mul_nonneg (sq_nonneg j) q.le,mul_nonneg hj p.le]
    linarith
  have y : a/(a+j+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have g : 2*(a/(a+j+1))*v ≤ 4*L := by nlinarith [mul_le_mul_of_nonneg_right y w]
  exact le_trans (mul_le_mul_of_nonneg_left b (by positivity)) (mul_le_mul_of_nonneg_right g (by positivity))
theorem shortLoss (a j L : ℝ) (ha : 10001 ≤ a) (hj : 0 ≤ j) (hl : 9 ≤ L)
    (cube : 10*L^3 ≤ a+j) (h : j ≤ 2*L) :
    -4+(4+2*j*(j+1))/a + 4*L*(1/(L+1)+j/a) < 0 := by
  have p : 0 < a := by linarith
  have q : 0 < L := by linarith
  have b : 4+2*j*(j+1)+4*L*j ≤ 17*L^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*L+j by positivity)]
  have z : 17*L^2*(L+1) < 4*a := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg L)]
  field_simp
  linarith only [z,mul_le_mul_of_nonneg_right b (show 0 ≤ L+1 by positivity)]
theorem necessaryDelay (a j : ℕ) (ha : 10001 ≤ a) (h : 0 < resetScore a j) :
    2*log ↑(a+j:ℕ) < (j:ℝ) := by
  have p : 0 < a := by omega
  have r := mul_pos (show 0 < 16*(a:ℝ)^3 by positivity) h
  rw [scaledScore a j p] at r
  by_cases z : j=0
  · subst j
    simp [unitB,baseSum,unitM,mag,zeroState] at r
    nlinarith [mul_nonneg (show 0 ≤ (a:ℝ)/(a+1) by positivity) (sq_nonneg (speed a 0))]
  have y : 1 ≤ j := by omega
  have b : 10000 ≤ (a:ℝ)+j := by exact_mod_cast (show 10000 ≤ a+j by omega)
  obtain ⟨l,u⟩ := scaleSpeed a j ha y
  rw [Nat.cast_add]
  by_contra! bad
  have pa : (10001:ℝ) ≤ a := by exact_mod_cast ha
  have e := shortGain _ _ _ _ _ pa (Nat.cast_nonneg j) (largeLogs _ b).1 bad
    (unitSandwich a j p y).2.1 l u
  have g := shortLoss _ _ _ pa (Nat.cast_nonneg j) (largeLogs _ b).1 (cubeLog _ b) bad
  linarith only [prefixMax a j p y,r,e,g]
end WardShell
