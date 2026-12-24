import Window
import Enclosures
namespace WardShell

theorem initialCorrection : changeH 1 = -(1/8:ℝ) := by
  have t := stepCorrection 0
  norm_num [firstStep.1,firstStep.2] at t
  exact t

theorem removeOnlySquare (N : ℕ) (p : 0 < N) : block 0 N + 1/16 < 0 := by
  have s : block 0 1 = -(1/8:ℝ) := by simp [block,initialCorrection]
  by_cases e : N = 1
  · rw [e,s]
    norm_num
  have q := nextBlock 0 1
  rw [s] at q
  norm_num only [Nat.reduceAdd,firstStep.2] at q
  have diff : 0 < (stepH 2 - -1/4)^2 :=
    sq_pos_of_pos (by linarith [stepAt2.1])
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ N by omega)
  rw [hk,blockSplit]
  have b : block (0+2) k ≤ (stepH 2)^2 := upper 2 k
  linarith

theorem removeWholeFirst (N : ℕ) (p : 0 < N) :
    0 < block 0 (1+N) - changeH 1 := by
  rw [blockSplit,show block 0 1 = changeH 1 by simp [block],zero_add]
  linarith [(dropFirst N p).2]
end WardShell
