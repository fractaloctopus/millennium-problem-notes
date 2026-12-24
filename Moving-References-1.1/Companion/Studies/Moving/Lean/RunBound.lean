import Threshold
namespace WardShell
noncomputable def scaleA (k : ℕ) : ℝ := 1/(4*((k:ℝ)+1))

theorem firstCost (k : ℕ) (h : ¬ (k+1).Prime) :
    drift k 1 = -scaleA k ∧ control k 1 = -2*ratioW k 0*(scaleA k)^2 := by
  have e : drift k 1 = -scaleA k := by
    rw [(driftStart k).2]
    simp only [primeWeight,if_neg h,scaleA,zero_sub,neg_div]
  refine ⟨e,?_⟩
  rw [controlStep k 0,(driftStart k).1,e]
  simp only [control,Finset.range_zero,Finset.sum_empty]
  ring

theorem runGain (k m : ℕ) (run : ∀ i : ℕ, i ≤ m+1 → ¬ (k+i+1).Prime) :
    control k (m+1) < control k (m+1+1) := by
  have t := compositeStep k (m+1) (run _ le_rfl)
  have a := (compositeBounds k m (fun i hi => run i (by omega))).1
  have b := (compositeBounds k (m+1) run).1
  have c : 1/(4*posN k (m+1)) < 1/(4*posN k m) := by
    apply one_div_lt_one_div_of_lt
    · unfold posN; positivity
    · unfold posN; push_cast; linarith
  have p : 0 < posN k (m+1) := by unfold posN; positivity
  have n : drift k (m+1+1) < 0 := by
    linarith [show 0 < 1/(4*posN k (m+1)) by positivity]
  have d : drift k (m+1) < drift k (m+1+1) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ ((m+1:ℕ):ℝ)+2)
    rw [show 1/(2*posN k (m+1)) = 2*(1/(4*posN k (m+1))) by ring] at t
    linarith
  rw [controlStep k (m+1)]
  apply lt_add_of_pos_right
  apply mul_pos (by unfold ratioW; positivity)
  nlinarith [mul_pos_of_neg_of_neg n (sub_neg.mpr d)]

theorem prefixCap (k m : ℕ) (run : ∀ i : ℕ, i ≤ m → ¬ (k+i+1).Prime) :
    control k (m+1) ≤ -2*ratioW k 0*(scaleA k)^2 +
      ratioW k (m+1)*((scaleA k)^2-(drift k (m+1))^2) := by
  induction m with
  | zero =>
    obtain ⟨a,b⟩ := firstCost k (run 0 le_rfl)
    simp [a,b]
  | succ m ih =>
    have h := ih (fun i hi => run i (by omega))
    obtain ⟨l,u⟩ := compositeBounds k (m+1) run
    have t : (drift k (m+1+1))^2 ≤ (scaleA k)^2 := by
      have p : 0 < posN k (m+1) := by unfold posN; positivity
      have b := pow_le_pow_left₀ (le_trans (by positivity) l) u 2
      rw [neg_sq] at b
      exact b
    have inc : 0 ≤ ratioW k (m+1+1) - ratioW k (m+1) := by
      rw [weightGain]
      positivity
    rw [controlStep k (m+1)]
    linarith [mul_nonneg inc (sub_nonneg.mpr t),
      mul_nonneg (show 0 ≤ ratioW k (m+1) by unfold ratioW; positivity)
        (sq_nonneg (drift k (m+1+1)-drift k (m+1)))]

theorem lengthExclusion (k m : ℕ) (run : ∀ i : ℕ, i ≤ m → ¬ (k+i+1).Prime)
    (test : ratioW k (m+1)*((scaleA k)^2-(1/(4*posN k m))^2/2)
      ≤ 2*ratioW k 0*(scaleA k)^2) :
    ¬ reversedAt k (m+1+1) := by
  apply noNext
  have p : 0 < posN k m := by unfold posN; positivity
  have a := pow_le_pow_left₀ (by positivity) (compositeBounds k m run).1 2
  rw [neg_sq] at a
  linarith [prefixCap k m run,mul_le_mul_of_nonneg_left a
    (show 0 ≤ ratioW k (m+1) by unfold ratioW; positivity)]
end WardShell
