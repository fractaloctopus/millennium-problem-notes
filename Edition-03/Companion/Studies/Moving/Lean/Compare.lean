import Reset
open Finset
namespace WardShell

noncomputable def control (k m : ℕ) :=
  ∑ i ∈ range m, 2 * deltaE k (i+1) / (((k+i+1:ℕ):ℝ)+1)
noncomputable def ratioW (k i : ℕ) : ℝ := ((i:ℝ)+2)/((k:ℝ)+i+2)

theorem oldMass (n : ℕ) :
    (n:ℝ)*pastMean n = ∑ i ∈ range n, readingP i := by
  cases n with
  | zero => simp
  | succ n =>
    unfold pastMean
    have h : 0 < ((n+1:ℕ):ℝ) := by positivity
    field_simp
theorem memorySplit (k j : ℕ) :
    ((k:ℝ)+j)*pastMean (k+j) =
      (k:ℝ)*pastMean k + (j:ℝ)*(readingP k + localH k j) := by
  have h : (j:ℝ)*localH k j = ∑ i ∈ range j, localR k i := by
    cases j with
    | zero => simp
    | succ n =>
      unfold localH
      have p : 0 < ((n+1:ℕ):ℝ) := by positivity
      field_simp
  rw [← Nat.cast_add,oldMass,oldMass,sum_range_add,mul_add,h]
  simp [localR,sum_sub_distrib]
  <;> ring
theorem controlStep (k m : ℕ) :
    control k (m+1) = control k m + ratioW k m *
      ((drift k m)^2 - (drift k (m+1))^2 - (drift k (m+1)-drift k m)^2) := by
  unfold control ratioW
  rw [sum_range_succ,← freshTerm]
  push_cast
  rw [show (m:ℝ)+1+1=m+2 by ring,show (k:ℝ)+m+1+1=k+m+2 by ring]
  field_simp
theorem controlBudget (k m : ℕ) :
    control k m + ratioW k m * (drift k m)^2 =
      ∑ i ∈ range m, ((ratioW k (i+1)-ratioW k i)*(drift k (i+1))^2 -
        ratioW k i * (drift k (i+1)-drift k i)^2) := by
  induction m with
  | zero => simp [control,(driftStart k).1]
  | succ m ih =>
    rw [controlStep,sum_range_succ,← ih]
    ring
theorem weightGain (k i : ℕ) :
    ratioW k (i+1) - ratioW k i =
      (k:ℝ)/(((k:ℝ)+i+2)*((k:ℝ)+i+3)) := by
  unfold ratioW
  push_cast
  field_simp <;> ring
theorem compareAll (m : ℕ) (hm : 0 < m) :
    (0 < block 1 m ∧ fresh 1 m < 0) ∧
    (0 < block 2 m ∧ fresh 2 m < 0) ∧
    (block 19 m < 0 ∧ fresh 19 m < 0) := by
  have h := removeWholeFirst m hm
  rw [blockSplit] at h
  simp [block] at h
  exact ⟨⟨by simpa [block] using h,freshStrict _ _ hm⟩,
    ⟨alwaysThree _ hm,freshStrict _ _ hm⟩,alwaysTwenty _ hm,freshStrict _ _ hm⟩
end WardShell
