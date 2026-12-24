import RunState
namespace WardShell

theorem intervalGain (a j : ℕ) (ha : 0 < a) (hj : a ≤ j) (hi : j ≤ 8*a) :
    baseSum a a + (1/(36*(a:ℝ)))*(mag a a-mag a j) ≤ baseSum a j := by
  induction j,hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have l : (a:ℝ) ≤ j := by exact_mod_cast hj
    have u : (j:ℝ)+1 ≤ 8*a := by exact_mod_cast hi
    have w : 1 ≤ ((j:ℝ)+2)/((a:ℝ)+j+1)*2 := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    have m : 1/(36*(a:ℝ)) ≤ mag a (j+1) := by
      apply le_trans _ (magLower _ _ ha (by omega))
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    have q := mul_le_mul w m (by positivity) (by positivity)
    rw [one_mul] at q
    have v := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr (magFalls a j ha (by omega)))
    rw [baseStep]
    linarith only [ih (by omega),v]
theorem basePositive (a : ℕ) (ha : 144 ≤ a) : 0 < baseSum a (8*a) := by
  have h : 0 < a := by omega
  have p : (144:ℝ) ≤ a := by exact_mod_cast ha
  have l : 1/(8*(a:ℝ)) ≤ mag a a := by
    rw [show 8*(a:ℝ)=4*((a:ℝ)+a) by ring]
    exact magLower _ _ h h
  have u : mag a (8*a) ≤ 1/(16*(a:ℝ)) := by
    have b := magUpper a (8*a) h
    push_cast at b
    have n : 0 ≤ mag a (8*a) := le_trans (by positivity) (magLower a (8*a) h (by omega))
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have g := mul_le_mul_of_nonneg_left (sub_le_sub l u) (show 0 ≤ 1/(36*(a:ℝ)) by positivity)
  have b := baseRises a a h h
  rw [(startPair a h).2] at b
  have f : 0 < -1/(4*(a:ℝ)^2*(a+1)) +
      1/(36*(a:ℝ))*(1/(8*a)-1/(16*a)) := by
    field_simp
    linarith
  linarith only [f,b,g,intervalGain a (8*a) h (by omega) le_rfl]
theorem settledEight (a : ℕ) (ha : 144 ≤ a) : settled a (8*a) := by
  have p : (144:ℝ) ≤ a := by exact_mod_cast ha
  have h : 8 ≤ (a:ℝ)+↑(8*a:ℕ) := by push_cast; linarith
  have v := (logWindow _ h).2
  have d := magLower a (8*a) (by omega) (by omega)
  unfold mag at d
  refine ⟨by omega,h,?_,?_,basePositive a ha⟩
  · push_cast at v ⊢
    linarith
  · rw [neg_div]
    linarith
theorem uniformSuffix (a j : ℕ) (ha : 144 ≤ a) (hj : 8*a ≤ j)
    (ht : 6*thetaSum (a-1) ≤ ((a+j:ℕ):ℝ)) :
    ∀ i : ℕ, j ≤ i → ¬ eligible a i → ∀ k : ℕ, i ≤ k → ¬ eligible a k := by
  have s : settled a j := by
    clear ht
    induction j,hj using Nat.le_induction with
    | base => exact settledEight a ha
    | succ r hr ih => exact settledNext _ _ ih
  apply suffixShape a j _ s
  exact automaticLate _ _ (by rw [Nat.cast_add]; exact s.2.1) ht
theorem finiteReduction (a j : ℕ) (ha : 144 ≤ a) (hj : 8*a ≤ j)
    (ht : 6*thetaSum (a-1) ≤ ((a+j:ℕ):ℝ))
    (early : ∀ l i k : ℕ, l ≤ i → i ≤ k → k ≤ j →
        eligible a l → eligible a k → eligible a i) :
    ∀ l i k : ℕ, l ≤ i → i ≤ k → eligible a l → eligible a k → eligible a i := by
  intro l i k li ik hl hk
  by_cases ji : j ≤ i
  · exact Classical.byContradiction (fun h => uniformSuffix a j ha hj ht i ji h k ik hk)
  by_cases kj : k ≤ j
  · exact early l i k li ik kj hl hk
  have w : eligible a j :=
    Classical.byContradiction (fun h => uniformSuffix a j ha hj ht j le_rfl h k (by omega) hk)
  exact early l i j li (by omega) le_rfl hl w
end WardShell
