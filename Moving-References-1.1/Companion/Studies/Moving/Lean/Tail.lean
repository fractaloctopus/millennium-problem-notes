import HistoryBudget
import Mathlib.Analysis.Real.Sqrt
open Finset Real
namespace WardShell

noncomputable def block (k N : ℕ) := ∑ j ∈ range N, changeH (k+j+1)

theorem stepMass (n : ℕ) (h : 0 < n) :
    2*(n:ℝ)*((n:ℝ)+1)*stepH n = thetaSum n - n := by
  unfold stepH
  rw [meanStep,shiftedFormula n h]
  have p : 0 < (n:ℝ) := by positivity
  field_simp

theorem squareChange (n : ℕ) (h : 2 ≤ n) :
    16*((n:ℝ)-1)*(n:ℝ)^2 * changeH n =
      (8*(n:ℝ)*stepH n - (primeWeight n-1))^2 - (primeWeight n-1)^2 := by
  have old := stepMass (n-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,sub_add_cancel] at old
  have cur := stepMass n (by omega)
  have recu := thetaStep (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at recu
  rw [recu] at cur
  have step := stepCorrection (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at step
  rw [step]
  linear_combination 16*(n:ℝ)*stepH n * old - 16*(n:ℝ)*stepH n * cur

theorem logEnvelope (x : ℝ) (hx : 2 ≤ x) : log x ≤ √(x/2)+1 := by
  have p : 0 < x := by linarith
  have q : 0 < √(x/2)/2 := by positivity
  have a := Real.log_le_sub_one_of_pos q
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_sqrt (by positivity),
    Real.log_div p.ne' (by norm_num)] at a
  linarith

theorem weightSquare (n : ℕ) (h : 2 ≤ n) : (primeWeight n-1)^2 ≤ (n:ℝ)/2 := by
  have x : (2:ℝ) ≤ n := by exact_mod_cast h
  have v : 1 ≤ √((n:ℝ)/2) := by
    have m := Real.sqrt_le_sqrt (show (1:ℝ) ≤ n/2 by linarith)
    simpa using m
  have a : 0 ≤ primeWeight n ∧ primeWeight n ≤ √((n:ℝ)/2)+1 := by
    unfold primeWeight
    split
    · exact ⟨Real.log_nonneg (by linarith),logEnvelope _ x⟩
    · exact ⟨le_rfl,by linarith⟩
  have m : |primeWeight n - 1| ≤ √((n:ℝ)/2) := abs_le.mpr ⟨by linarith,by linarith⟩
  simpa only [sq_abs,Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)/2)] using
    pow_le_pow_left₀ (abs_nonneg _) m 2

theorem oneLoss (n : ℕ) (h : 2 ≤ n) :
    1/(32*(n:ℝ)) - 1/(32*((n:ℝ)-1)) ≤ changeH n := by
  have x : (2:ℝ) ≤ n := by exact_mod_cast h
  have p : 0 < (n:ℝ) := by linarith
  have q : 0 < (n:ℝ)-1 := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 16*((n:ℝ)-1)*(n:ℝ)^2 by positivity)
  rw [squareChange n h,show 16*((n:ℝ)-1)*(n:ℝ)^2*(1/(32*n)-1/(32*((n:ℝ)-1))) =
    -(n:ℝ)/2 by field_simp; ring]
  linarith [weightSquare n h,sq_nonneg (8*(n:ℝ)*stepH n - (primeWeight n-1))]

theorem blockLower (k N : ℕ) (hk : 0 < k) :
    1/(32*((k:ℝ)+N)) - 1/(32*(k:ℝ)) ≤ block k N := by
  unfold block
  induction N with
  | zero => simp
  | succ m ih =>
    have t := oneLoss (k+m+1) (by omega)
    rw [Nat.cast_succ,Nat.cast_add,add_sub_cancel_right] at t
    rw [sum_range_succ,Nat.cast_succ,← add_assoc]
    linarith

theorem secondGain : 1/36 ≤ changeH 2 := by
  have a : thetaSum 2 = log 2 := by
    rw [show thetaSum 2 = thetaSum 1 + primeWeight 2 from thetaStep 1,
      show thetaSum 1 = thetaSum 0 + primeWeight 1 from thetaStep 0]
    norm_num [thetaSum,primeWeight,Nat.prime_two]
  have b := stepMass 2 (by decide)
  rw [a] at b
  norm_num at b
  have v := stepCorrection 1
  rw [firstStep.2] at v
  norm_num at v
  have lo := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hi := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith [mul_nonneg (show 0 ≤ stepH 2 + 1/6 by linarith)
    (show 0 ≤ -(1/12:ℝ) - stepH 2 by linarith)]

theorem dropFirst (N : ℕ) (hn : 0 < N) :
    7/576 + 1/(32*((N:ℝ)+1)) ≤ block 1 N ∧ 0 < block 1 N := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e : block 1 (m+1) = changeH 2 + block 2 m := by
    unfold block
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show 1+(i+1)+1 = 2+i+1 by omega]
  have b := blockLower 2 m (by decide)
  rw [e,Nat.cast_succ, show (m:ℝ)+1+1 = 2+m by ring]
  norm_num only [Nat.cast_ofNat] at b
  constructor
  · linarith [secondGain]
  · linarith [secondGain,show 0 < 1/(32*(2+(m:ℝ))) by positivity]
end WardShell
