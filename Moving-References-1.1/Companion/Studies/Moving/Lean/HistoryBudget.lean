import MovingHistory
open Finset
namespace WardShell

noncomputable def stepH (n : ℕ) := pastMean (n+1) - pastMean n
noncomputable def changeH (n : ℕ) :=
  2 * (excess shifted n - excess (fun j => readingP j - pastMean n) n) / ((n:ℝ)+1)

theorem stepCorrection (n : ℕ) :
    changeH (n+1) = (stepH n)^2 - (stepH (n+1))^2 - (stepH (n+1)-stepH n)^2 := by
  have s : secondP pastMean (n+1) = stepH (n+1)-stepH n := by
    unfold secondP stepH
    rw [Nat.add_sub_cancel]
    ring
  have d : stepH (n+1) = shifted (n+1) / (((n+1:ℕ):ℝ)+1) := meanStep _
  unfold changeH
  rw [movingCorrection,s,d]
  ring

theorem windowBudget (k N : ℕ) :
    (∑ j ∈ range N, changeH (k+j+1)) =
      (stepH k)^2 - (stepH (k+N))^2 -
      ∑ j ∈ range N, (stepH (k+j+1)-stepH (k+j))^2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,stepCorrection,← Nat.add_assoc k n 1]
    ring

theorem firstStep : stepH 0 = 0 ∧ stepH 1 = -1/4 := by
  have r : readingP 0 = 0 := by simp [readingP]
  have a : pastMean 0 = 0 := by simp [pastMean]
  have b : pastMean 1 = 0 := by simp [pastMean,r]
  unfold stepH
  rw [meanStep 0,meanStep 1]
  unfold shifted
  rw [a,b,readingStep 0,r]
  norm_num [primeWeight]

theorem prefixLoss (N : ℕ) (hn : 0 < N) :
    (∑ j ∈ range N, changeH (j+1)) ≤ -(1/16:ℝ) - (stepH N)^2 := by
  have b := windowBudget 0 N
  simp only [zero_add,firstStep.1] at b
  have l : (stepH (0+1)-stepH 0)^2 ≤
      ∑ j ∈ range N, (stepH (j+1)-stepH j)^2 :=
    Finset.single_le_sum (f := fun j => (stepH (j+1)-stepH j)^2)
      (fun i _ => sq_nonneg _) (mem_range.mpr hn)
  rw [zero_add,firstStep.1,firstStep.2] at l
  rw [b]
  linarith

theorem sameSignAtPrime (n : ℕ) (hn : 3 ≤ n) (p : n.Prime) :
    0 < excess shifted n ↔ 0 < excess (fun j => readingP j - pastMean n) n := by
  have e : costP (fun j => readingP j - pastMean n) n = costP readingP n := by
    unfold costP
    ring
  rw [movingPrime n hn p]
  unfold excess
  rw [e,sub_pos,primeCentered n hn p]
end WardShell
