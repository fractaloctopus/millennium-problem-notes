import Suffix
namespace WardShell

noncomputable def mag (a j : ℕ) := -(zeroState a j).1
noncomputable def baseSum (a j : ℕ) := (zeroState a j).2
theorem startPair (a : ℕ) (ha : 0 < a) :
    mag a 1 = 1/(4*(a:ℝ)) ∧
    baseSum a 1 = -1/(4*(a:ℝ)^2*(a+1)) := by
  unfold mag baseSum
  rw [zeroState,zeroState]
  norm_num [gain]
  constructor <;> field_simp <;> ring
theorem magRec (a j : ℕ) (ha : 0 < a) :
    ((j:ℝ)+2)*mag a (j+1) = j*mag a j + 1/(2*((a:ℝ)+j)) := by
  unfold mag
  rw [zeroState]
  dsimp only
  field_simp <;> ring
theorem magLower (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) :
    1/(4*((a:ℝ)+j)) ≤ mag a j := by
  induction j,hj using Nat.le_induction with
  | base =>
    rw [(startPair a ha).1]
    exact one_div_le_one_div_of_le (by positivity) (by norm_num)
  | succ j hj ih =>
    have m := magRec a j ha
    rw [show 1/(2*((a:ℝ)+j)) = 2*(1/(4*((a:ℝ)+j))) by field_simp <;> ring] at m
    have b : 1/(4*((a:ℝ)+j)) ≤ mag a (j+1) := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+2)
      linarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) j)]
    apply le_trans _ b
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
theorem magUpper (a j : ℕ) (ha : 0 < a) : ((j:ℝ)+1)*mag a j ≤ 1/2 := by
  induction j with
  | zero => norm_num [mag,zeroState]
  | succ j ih =>
    have p : (j:ℝ)+1 ≤ (a:ℝ)+j := by
      have h : (1:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have q := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg (α := ℝ) j)
    have e : 1/(2*((a:ℝ)+j)) ≤ 1/(2*((j:ℝ)+1)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [Nat.cast_succ,show (j:ℝ)+1+1=j+2 by ring,magRec a j ha]
    apply le_trans (add_le_add (le_refl _) e)
    field_simp
    linarith
theorem magFalls (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) :
    mag a (j+1) ≤ mag a j := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+2)
  rw [magRec a j ha,show 1/(2*((a:ℝ)+j)) = 2*(1/(4*((a:ℝ)+j))) by field_simp <;> ring]
  linarith [magLower a j ha hj]
theorem baseStep (a j : ℕ) :
    baseSum a (j+1) = baseSum a j +
      (((j:ℝ)+2)/((a:ℝ)+j+1)*2*mag a (j+1))*(mag a j-mag a (j+1)) := by
  unfold baseSum mag
  rw [zeroState]
  dsimp only [gain]
  ring
theorem baseRises (a j : ℕ) (ha : 0 < a) (hj : 1 ≤ j) :
    baseSum a 1 ≤ baseSum a j := by
  induction j,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [baseStep a j]
    have h : 0 ≤ mag a (j+1) := le_trans (by positivity) (magLower a (j+1) ha (by omega))
    apply ih.trans
    apply le_add_of_nonneg_right
    apply mul_nonneg _ (sub_nonneg.mpr (magFalls a j ha hj))
    exact mul_nonneg (by positivity) h
end WardShell
