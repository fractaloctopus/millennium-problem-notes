import HistoryBudget
namespace WardShell
noncomputable def contrast (f h : ℕ → ℝ) (n : ℕ) (c : ℝ) :=
  excess (fun j => f j - (h j+c)) n - excess (fun j => f j - (h n+c)) n

theorem offsetContrast (f h : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    contrast f h n c = -(f n - h n - c) * secondP h n := by
  unfold contrast
  rw [referenceShift f (fun j => h j+c)]
  unfold secondP
  ring

theorem blindAtCenter (f h : ℕ → ℝ) (n : ℕ) :
    contrast f h n (f n - h n) = 0 := by
  rw [offsetContrast]
  ring

theorem recoverCurvature (f h : ℕ → ℝ) (n : ℕ) (a b : ℝ) (diff : a ≠ b) :
    (contrast f h n b - contrast f h n a) / (b-a) = secondP h n := by
  rw [offsetContrast,offsetContrast]
  apply (div_eq_iff (sub_ne_zero.mpr diff.symm)).mpr
  ring

theorem actualContrast (n : ℕ) :
    contrast readingP pastMean n 0 = changeH n * ((n:ℝ)+1)/2 := by
  simp only [contrast,add_zero,changeH]
  unfold shifted
  have p : 0 < (n:ℝ)+1 := by positivity
  field_simp
  <;> ring
end WardShell
