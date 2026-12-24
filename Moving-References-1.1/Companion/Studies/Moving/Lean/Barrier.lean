import Entry
open Real Finset
namespace WardShell

theorem startBarrier (a j : ℕ) (t : ℝ) (ha : 10001 ≤ a)
    (hi : 20*t ≤ 21*↑(a-1:ℕ)) (hj : 2*log ↑(a+j:ℕ) ≤ (j:ℝ))
    (neg : retainedScore a t j < 0) : t+log ↑(a+j:ℕ) ≤ ↑(a+j:ℕ) := by
  by_contra! h
  let k : ℝ := ↑(a-1:ℕ)
  let x : ℝ := ↑(a+j:ℕ)
  let w := 2*k*(k+1)
  have hk : 10000 ≤ k := by unfold k; exact_mod_cast (show 10000 ≤ a-1 by omega)
  have xx : x = k+j+1 := by
    unfold x k
    rw [Nat.cast_add,Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one]; ring
  have hx : k+1 ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨l,b⟩ := largeLogs x (by linarith)
  have h0 : x ≤ t+log x := le_of_lt h
  have kp : 0 < k := by linarith
  have xp : 0 < x := by linarith
  have en := energyGap j (log x) (t-k) l hj (by linarith)
  have start : w*oldZero t (a-1) = t-k := by
    change 2*k*(k+1)*((t-k)/(2*k*(k+1))) = _
    field_simp
  have term : (w*arrive t (a+j))^2 ≤ (t-k-(j+1-log x))^2 := by
    change (w*((t+log x-x)/(2*x*(x+1))))^2 ≤ _
    have p : 0 ≤ t+log x-x := by linarith
    apply pow_le_pow_left₀ (by unfold w; positivity)
    rw [show t-k-(j+1-log x)=t+log x-x by linarith]
    unfold w
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right
      (show k*(k+1) ≤ x*(x+1) by nlinarith) p]
  have jump : (w*(arrive t (a+j)-oldZero t (a+j-1)))^2 ≤ (log x-4/5)^2 := by
    have z := endScale k x t hk hx hi h0
    unfold arrive oldZero
    rw [Nat.cast_sub (by omega : 1 ≤ a+j),Nat.cast_one,sub_add_cancel]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) z 2
  have sum : w^2 * (∑ i ∈ range j, (oldZero t (a+i)-oldZero t (a+i-1))^2) ≤ (j:ℝ)*(11/10)^2 := by
    rw [Finset.mul_sum]
    apply le_trans (b := ∑ _i ∈ range j, (11/10:ℝ)^2)
    · apply sum_le_sum
      intro i ip
      have ij := mem_range.mp ip
      have y : k+1 ≤ ((a+i:ℕ):ℝ) := by
        unfold k
        rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one,sub_add_cancel]
        exact_mod_cast (show a ≤ a+i by omega)
      have pre : ((a+i:ℕ):ℝ) ≤ t+log ↑(a+i:ℕ) := by
        exact le_of_not_gt (fun e => (not_lt_of_ge
          (staysPastLog a i j ha ij.le t e.le)) h)
      have z := initialScale k _ t hk y hi pre
      unfold oldZero
      rw [Nat.cast_sub (by omega : 1 ≤ a+i),Nat.cast_one,sub_add_cancel,← mul_pow,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) z 2
    · simp
  have wp : 0 < w := by unfold w; positivity
  have r := mul_neg_of_pos_of_neg (sq_pos_of_pos wp) neg
  unfold retainedScore potential charge at r
  rw [mul_sub,mul_sub,mul_add,← mul_pow,start,← mul_pow,← mul_pow] at r
  linarith only [r,en,sum,jump,term]
end WardShell
