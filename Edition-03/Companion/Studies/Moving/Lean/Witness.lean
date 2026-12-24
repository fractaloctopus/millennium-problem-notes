import Compare
namespace WardShell

theorem stepRec (k j : ℕ) :
    ((j:ℝ)+2)*drift k (j+1) = (j:ℝ)*drift k j +
      (primeWeight (k+j+1)-1)/(2*((k:ℝ)+j+1)) := by
  have a : ((j:ℝ)+1)*drift k j = localR k j - localH k j := by
    rw [driftUpdate]
    field_simp
  have b : ((j:ℝ)+2)*drift k (j+1) = localR k (j+1) - localH k (j+1) := by
    rw [driftUpdate,Nat.cast_add,Nat.cast_one,show (j:ℝ)+1+1=j+2 by ring]
    field_simp
  have c : localR k (j+1) = localR k j + (primeWeight (k+j+1)-1)/(2*((k:ℝ)+j+1)) := by
    unfold localR
    rw [← Nat.add_assoc,readingStep,Nat.cast_add]
    ring
  rw [b,c]
  unfold drift at *
  linear_combination -a
theorem baseBound : 0 = drift 113 0 ∧ control 113 0 ≥ -(17/100000000:ℝ) := by
  simp [control,(driftStart 113).1]
  <;> norm_num

theorem atIndex114 : (-1/456) = drift 113 1 ∧ control 113 1 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := baseBound
  have t := stepRec 113 0
  rw [← hd,show primeWeight (113+0+1) = 0 by simp [primeWeight,show ¬ (113+0+1).Prime by decide]] at t
  norm_num at t
  have he : (-1/456) = drift 113 (0+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 0,← hd,← he]
  simp [control,ratioW] <;> norm_num
theorem atIndex115 : (-343/157320) = drift 113 2 ∧ control 113 2 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex114
  have t := stepRec 113 1
  rw [← hd,show primeWeight (113+1+1) = 0 by simp [primeWeight,show ¬ (113+1+1).Prime by decide]] at t
  norm_num at t
  have he : (-343/157320) = drift 113 (1+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 1,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex116 : (-39559/18249120) = drift 113 3 ∧ control 113 3 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex115
  have t := stepRec 113 2
  rw [← hd,show primeWeight (113+2+1) = 0 by simp [primeWeight,show ¬ (113+2+1).Prime by decide]] at t
  norm_num at t
  have he : (-39559/18249120) = drift 113 (2+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 2,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex117 : (-2556641/1186192800) = drift 113 4 ∧ control 113 4 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex116
  have t := stepRec 113 3
  rw [← hd,show primeWeight (113+3+1) = 0 by simp [primeWeight,show ¬ (113+3+1).Prime by decide]] at t
  norm_num at t
  have he : (-2556641/1186192800) = drift 113 (3+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 3,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex118 : (-224978869/104978062800) = drift 113 5 ∧ control 113 5 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex117
  have t := stepRec 113 4
  rw [← hd,show primeWeight (113+4+1) = 0 by simp [primeWeight,show ¬ (113+4+1).Prime by decide]] at t
  norm_num at t
  have he : (-224978869/104978062800) = drift 113 (4+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 4,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex119 : (-37270291691/17489345262480) = drift 113 6 ∧ control 113 6 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex118
  have t := stepRec 113 5
  rw [← hd,show primeWeight (113+5+1) = 0 by simp [primeWeight,show ¬ (113+5+1).Prime by decide]] at t
  norm_num at t
  have he : (-37270291691/17489345262480) = drift 113 (5+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 5,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex120 : (-98831340691/46638254033280) = drift 113 7 ∧ control 113 7 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex119
  have t := stepRec 113 6
  rw [← hd,show primeWeight (113+6+1) = 0 by simp [primeWeight,show ¬ (113+6+1).Prime by decide]] at t
  norm_num at t
  have he : (-98831340691/46638254033280) = drift 113 (6+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 6,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex121 : (-15289896083131/7255579806034560) = drift 113 8 ∧ control 113 8 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex120
  have t := stepRec 113 7
  rw [← hd,show primeWeight (113+7+1) = 0 by simp [primeWeight,show ¬ (113+7+1).Prime by decide]] at t
  norm_num at t
  have he : (-15289896083131/7255579806034560) = drift 113 (7+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 7,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex122 : (-1159420530009571/553237960210135200) = drift 113 9 ∧ control 113 9 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex121
  have t := stepRec 113 8
  rw [← hd,show primeWeight (113+8+1) = 0 by simp [primeWeight,show ¬ (113+8+1).Prime by decide]] at t
  norm_num at t
  have he : (-1159420530009571/553237960210135200) = drift 113 (8+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 8,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex123 : (-57781389141691211/27723368894974552800) = drift 113 10 ∧ control 113 10 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex122
  have t := stepRec 113 9
  rw [← hd,show primeWeight (113+9+1) = 0 by simp [primeWeight,show ¬ (113+9+1).Prime by decide]] at t
  norm_num at t
  have he : (-57781389141691211/27723368894974552800) = drift 113 (9+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 9,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex124 : (-2137765174579609451/1031309322893053364160) = drift 113 11 ∧ control 113 11 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex123
  have t := stepRec 113 10
  rw [← hd,show primeWeight (113+10+1) = 0 by simp [primeWeight,show ¬ (113+10+1).Prime by decide]] at t
  norm_num at t
  have he : (-2137765174579609451/1031309322893053364160) = drift 113 (10+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 10,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex125 : (-62819668663517994131/30470502721840213032000) = drift 113 12 ∧ control 113 12 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex124
  have t := stepRec 113 11
  rw [← hd,show primeWeight (113+11+1) = 0 by simp [primeWeight,show ¬ (113+11+1).Prime by decide]] at t
  norm_num at t
  have he : (-62819668663517994131/30470502721840213032000) = drift 113 (11+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 11,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem atIndex126 : (-3471233005170046411/1692805706768900724000) = drift 113 13 ∧ control 113 13 ≥ -(17/100000000:ℝ) := by
  obtain ⟨hd,hc⟩ := atIndex125
  have t := stepRec 113 12
  rw [← hd,show primeWeight (113+12+1) = 0 by simp [primeWeight,show ¬ (113+12+1).Prime by decide]] at t
  norm_num at t
  have he : (-3471233005170046411/1692805706768900724000) = drift 113 (12+1) := by norm_num; linarith
  refine ⟨he,?_⟩
  rw [controlStep 113 12,← hd,← he]
  norm_num [ratioW] <;> linarith
theorem positiveControl : 0 < control 113 14 := by
  obtain ⟨hd,hc⟩ := atIndex126
  have t := stepRec 113 13
  rw [← hd,show primeWeight (113+13+1) = Real.log 127 by
    simp [primeWeight,show (113+13+1).Prime by decide]] at t
  have h := logBracket 127 894 (by decide) (by rw [show (894:ℕ) = 200*4+94 by decide, pow_add, pow_mul]; norm_num) (by rw [show (894+1:ℕ) = 200*4+95 by decide, pow_add, pow_mul]; norm_num)
  norm_num at t h
  have l : -(78/100000:ℝ) ≤ drift 113 14 := by linarith [h.1]
  have u : drift 113 14 ≤ -(75/100000:ℝ) := by linarith [h.2]
  rw [controlStep 113 13,← hd]
  norm_num [ratioW]
  nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
end WardShell
