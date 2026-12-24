import History
open Finset
namespace WardShell

noncomputable def shifted (n : ℕ) := readingP n - pastMean n
noncomputable def excess (f : ℕ → ℝ) (n : ℕ) :=
  secondP (fun j => f j ^ 2 / 2) n - costP f n

theorem referenceShift (f g : ℕ → ℝ) (n : ℕ) :
    excess (fun i => f i - g i) n =
      excess (fun i => f i - g n) n - (f n-g n)*secondP g n := by
  unfold excess
  rw [discreteBalance,discreteBalance]
  unfold secondP
  ring

theorem meanStep (n : ℕ) :
    pastMean (n+1) - pastMean n = shifted n / ((n:ℝ)+1) := by
  cases n with
  | zero => simp [pastMean,shifted,readingP]
  | succ n =>
    unfold shifted pastMean
    rw [sum_range_succ (n := n+1),Nat.cast_succ (n+1)]
    have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
    field_simp
    <;> ring

theorem thetaStep (n : ℕ) :
    thetaSum (n+1) = thetaSum n + primeWeight (n+1) := by
  unfold thetaSum
  rw [sum_range_succ]

theorem movingCorrection (n : ℕ) :
    excess shifted n = excess (fun i => readingP i - pastMean n) n -
      shifted n * secondP pastMean n :=
  referenceShift readingP pastMean n

theorem shiftedFormula (n : ℕ) (hn : 0 < n) :
    shifted n = (thetaSum n - n)/(2*(n:ℝ)) := by
  rw [← centerMass n hn]
  unfold shifted
  have pos : 0 < (n:ℝ) := by positivity
  field_simp

theorem movingCurve (n : ℕ) (hn : 3 ≤ n) :
    2*(n:ℝ)*((n:ℝ)+1)*secondP shifted n =
      2*thetaSum (n-1)/((n:ℝ)-1) + (n:ℝ)*primeWeight (n+1) -
        ((n:ℝ)+2)*primeWeight n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have prev : 0 < (n:ℝ)-1 := by linarith
  have e := thetaStep (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  unfold secondP
  rw [shiftedFormula (n+1) (by omega),shiftedFormula n (by omega),
    shiftedFormula (n-1) (by omega), thetaStep n, e, Nat.cast_succ,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  field_simp
  <;> ring

theorem priorBounds (n : ℕ) (hn : 3 ≤ n) :
    0 < thetaSum (n-1)/((n:ℝ)-1) ∧ thetaSum (n-1)/((n:ℝ)-1) ≤ Real.log n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ)-1 := by linarith
  have lg : 0 < Real.log n := Real.log_pos (by linarith)
  unfold thetaSum
  constructor
  · apply div_pos _ pos
    apply Finset.sum_pos'
    · intro i _
      unfold primeWeight
      split
      · apply Real.log_nonneg
        exact_mod_cast (show 1 ≤ i+1 by omega)
      · exact le_rfl
    · refine ⟨1,mem_range.mpr (by omega),?_⟩
      change 0 < primeWeight 2
      simp only [primeWeight,if_pos Nat.prime_two]
      apply Real.log_pos
      norm_num
  · apply (div_le_iff₀ pos).mpr
    calc
      _ ≤ ∑ _i ∈ range (n-1), Real.log n := by
        apply Finset.sum_le_sum
        intro i hi
        have lt := mem_range.mp hi
        unfold primeWeight
        split
        · exact Real.log_le_log (by positivity) (by exact_mod_cast (show i+1 ≤ n by omega))
        · exact lg.le
      _ = _ := by
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,mul_comm]

theorem movingSigns (n : ℕ) (hn : 3 ≤ n) :
    (n.Prime → secondP shifted n < 0) ∧ (¬ n.Prime → 0 < secondP shifted n) := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have scale : 0 < 2*(n:ℝ)*((n:ℝ)+1) := by positivity
  have z := movingCurve n hn
  obtain ⟨p,q⟩ := priorBounds n hn
  have u : 0 < Real.log n := p.trans_le q
  have m : 2*thetaSum (n-1)/((n:ℝ)-1) = 2*(thetaSum (n-1)/((n:ℝ)-1)) := by ring
  rw [m] at z
  constructor
  · intro hp
    have next : ¬ (n+1).Prime := by
      intro k
      have i := hp.eq_two_or_odd
      have j := k.eq_two_or_odd
      omega
    rw [show primeWeight (n+1) = 0 by simp [primeWeight,next],
        show primeWeight n = Real.log n by simp [primeWeight,hp]] at z
    apply neg_of_mul_neg_right _ scale.le
    nlinarith [mul_pos pos u]
  · intro hp
    have a : 0 ≤ primeWeight (n+1) := by
      unfold primeWeight
      split
      · apply Real.log_nonneg
        exact_mod_cast (show 1 ≤ n+1 by omega)
      · exact le_rfl
    rw [show primeWeight n = 0 by simp [primeWeight,hp]] at z
    apply pos_of_mul_pos_right _ scale.le
    nlinarith [mul_nonneg pos.le a]

theorem movingPrime (n : ℕ) (hn : 3 ≤ n) (hp : n.Prime) :
    0 < excess shifted n ↔ thetaSum n < n := by
  unfold excess
  rw [discreteBalance]
  have e := (movingSigns n hn).1 hp
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [shiftedFormula n (by omega)]
  constructor
  · intro h
    by_contra! h0
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr h0) (by positivity)) e.le)) h
  · exact fun h => mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr h) (by positivity)) e
end WardShell
