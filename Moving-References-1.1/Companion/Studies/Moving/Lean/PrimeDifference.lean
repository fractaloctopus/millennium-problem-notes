import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
namespace WardShell

noncomputable def primeWeight (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0
noncomputable def readingP (n : ℕ) : ℝ :=
  ∑ i ∈ Ioc 0 n, (primeWeight i - 1) / (2 * (i : ℝ))
noncomputable def secondP (f : ℕ → ℝ) (n : ℕ) :=
  f (n+1) - 2 * f n + f (n-1)
noncomputable def costP (f : ℕ → ℝ) (n : ℕ) :=
  ((f (n+1) - f n)^2 + (f n - f (n-1))^2)/2

theorem discreteBalance (f : ℕ → ℝ) (n : ℕ) :
    secondP (fun i => f i ^ 2 / 2) n - costP f n = f n * secondP f n := by
  unfold secondP costP
  ring

theorem readingStep (n : ℕ) :
    readingP (n+1) = (primeWeight (n+1) - 1) / (2*((n:ℝ)+1)) + readingP n := by
  have e : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
    ext i
    simp only [mem_insert,mem_Ioc]
    omega
  unfold readingP
  rw [e, sum_insert (by simp),Nat.cast_succ]

theorem readingCurvature (n : ℕ) (h : 3 ≤ n) :
    (n.Prime → secondP readingP n < 0) ∧ (¬ n.Prime → 0 < secondP readingP n) := by
  have hn : (3:ℝ) ≤ n := by exact_mod_cast h
  have pos : 0 < (n:ℝ) := by linarith
  have back := readingStep (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,
    sub_add_cancel] at back
  have eq : secondP readingP n =
      (primeWeight (n+1)-1)/(2*((n:ℝ)+1)) - (primeWeight n-1)/(2*(n:ℝ)) := by
    unfold secondP
    rw [readingStep n,back]
    ring
  rw [eq]
  constructor
  · intro hp
    have next : ¬ (n+1).Prime := by
      intro k
      have j := hp.eq_two_or_odd
      have l := k.eq_two_or_odd
      omega
    simp only [primeWeight,if_pos hp,if_neg next]
    have lo := Real.one_sub_inv_le_log_of_pos pos
    have hn' : 1 / (n:ℝ) ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hn
    rw [one_div] at hn'
    have lg : 1/2 < Real.log (n:ℝ) := by linarith
    field_simp
    <;> nlinarith
  · intro hp
    have a : 0 ≤ primeWeight (n+1) := by
      unfold primeWeight
      split
      · apply Real.log_nonneg
        exact_mod_cast (show 1 ≤ n+1 by omega)
      · exact le_rfl
    rw [show primeWeight n = 0 by simp [primeWeight,hp]]
    field_simp
    <;> nlinarith [mul_nonneg pos.le a]

theorem negativeReading (n : ℕ) (h : 3 ≤ n) (hr : readingP n < 0) :
    costP readingP n < secondP (fun i => readingP i ^ 2 / 2) n ↔ n.Prime := by
  rw [← sub_pos,discreteBalance]
  constructor
  · intro ht
    by_contra k
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hr.le
      ((readingCurvature n h).2 k).le)) ht
  · exact fun hp => mul_pos_of_neg_of_neg hr ((readingCurvature n h).1 hp)
end WardShell
