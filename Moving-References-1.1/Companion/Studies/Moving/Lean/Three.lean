import Enclosures
import Window
namespace WardShell

theorem threeGains :
    57/10000 ≤ changeH 3 ∧ -(7/10000) ≤ changeH 4 ∧ changeH 4 < 0 ∧
    14/10000 ≤ changeH 5 := by
  obtain ⟨l2,u2⟩ := stepAt2
  obtain ⟨l3,u3⟩ := stepAt3
  obtain ⟨l4,u4⟩ := stepAt4
  obtain ⟨l5,u5⟩ := stepAt5
  have e3 : changeH 3 = 2*(-stepH 3)*(stepH 3-stepH 2) := by
    have h := stepCorrection 2
    norm_num at h
    linarith
  have e4 : changeH 4 = -(2*(-stepH 4)*(stepH 3-stepH 4)) := by
    have h := stepCorrection 3
    norm_num at h
    linarith
  have e5 : changeH 5 = 2*(-stepH 5)*(stepH 5-stepH 4) := by
    have h := stepCorrection 4
    norm_num at h
    linarith
  rw [e3,e4,e5]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ -stepH 3 - 50/1000 by linarith)
      (show 0 ≤ stepH 3-stepH 2-57/1000 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 56/1000 + stepH 4 by linarith)
      (show 0 ≤ stepH 3-stepH 4 by linarith)]
  · exact neg_neg_of_pos (mul_pos (by linarith) (by linarith))
  · nlinarith [mul_nonneg (show 0 ≤ -stepH 5 - 26/1000 by linarith)
      (show 0 ≤ stepH 5-stepH 4-28/1000 by linarith)]

theorem alwaysThree (N : ℕ) (p : 0 < N) : 0 < block 2 N := by
  obtain ⟨a,b,_,c⟩ := threeGains
  have one : block 2 1 = changeH 3 := by simp [block]
  have two : block 2 2 = changeH 3 + changeH 4 := by
    norm_num [block,Finset.sum_range_succ]
  have three : block 2 3 = changeH 3 + changeH 4 + changeH 5 := by
    norm_num [block,Finset.sum_range_succ]
  by_cases h : N ≤ 2
  · rcases (show N = 1 ∨ N = 2 by omega) with e|e
    · rw [e,one]; linarith
    · rw [e,two]; linarith
  · have q : 1/(32*((2+3:ℕ):ℝ)) ≤ block 2 3 := by
      norm_num
      linarith
    have z := staysPositive 2 3 (by decide) q (N-3)
    rwa [Nat.add_sub_of_le (by omega : 3 ≤ N)] at z

theorem reversalFour : block 3 1 < 0 ∧ 0 < block 3 2 := by
  obtain ⟨_,a,b,c⟩ := threeGains
  norm_num [block,Finset.sum_range_succ]
  constructor <;> linarith
end WardShell
