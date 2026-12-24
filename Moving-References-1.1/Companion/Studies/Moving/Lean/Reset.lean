import Three
import Initial
import Twenty
open Finset
namespace WardShell

noncomputable def localR (k j : ℕ) := readingP (k+j) - readingP k
noncomputable def localH (k j : ℕ) := (∑ i ∈ range j, localR k i) / (j:ℝ)
noncomputable def drift (k j : ℕ) := localH k (j+1) - localH k j
noncomputable def deltaE (k j : ℕ) :=
  excess (fun i => localR k i - localH k i) j -
  excess (fun i => localR k i - localH k j) j
noncomputable def fresh (k m : ℕ) :=
  ∑ i ∈ range m, 2 * deltaE k (i+1) / (((i+1:ℕ):ℝ)+1)

theorem driftUpdate (k j : ℕ) :
    drift k j = (localR k j - localH k j) / ((j:ℝ)+1) := by
  cases j with
  | zero => simp [drift,localH,localR]
  | succ n =>
    unfold drift localH
    rw [sum_range_succ (n := n+1),Nat.cast_succ (n+1)]
    have hn : 0 < ((n+1:ℕ):ℝ) := by positivity
    field_simp <;> ring
theorem driftStart (k : ℕ) :
    drift k 0 = 0 ∧ drift k 1 = (primeWeight (k+1)-1)/(4*((k:ℝ)+1)) := by
  constructor
  · simp [driftUpdate,localH,localR]
  · simp [driftUpdate,localH,localR,readingStep k]
    field_simp <;> ring
theorem freshTerm (k i : ℕ) :
    2 * deltaE k (i+1) / (((i+1:ℕ):ℝ)+1) =
    (drift k i)^2 - (drift k (i+1))^2 - (drift k (i+1)-drift k i)^2 := by
  have h : secondP (localH k) (i+1) = drift k (i+1)-drift k i := by
    unfold secondP drift
    rw [Nat.add_sub_cancel]
    ring
  unfold deltaE
  rw [referenceShift,h,driftUpdate k (i+1)]
  ring
theorem freshBudget (k m : ℕ) :
    fresh k m = -(drift k m)^2 -
      ∑ i ∈ range m, (drift k (i+1)-drift k i)^2 := by
  unfold fresh
  induction m with
  | zero => simp [(driftStart k).1]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,freshTerm]
    ring
theorem weightNe (n : ℕ) : primeWeight n ≠ 1 := by
  unfold primeWeight
  split
  next p =>
    by_cases h : n = 2
    · subst n
      norm_num
      linarith [Real.log_two_lt_d9]
    · have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by have := p.two_le; omega)
      have t := (logBracket 3 202 (by decide) (by norm_num) (by norm_num)).1
      norm_num at t
      linarith [Real.log_le_log (by norm_num : (0:ℝ) < 3) h3]
  next => norm_num
theorem freshStrict (k m : ℕ) (hm : 0 < m) : fresh k m < 0 := by
  have h : drift k 1 ≠ 0 := by
    rw [(driftStart k).2]
    exact div_ne_zero (sub_ne_zero.mpr (weightNe _)) (by positivity)
  have b := Finset.single_le_sum (f := fun i => (drift k (i+1)-drift k i)^2)
      (fun i _ => sq_nonneg _) (mem_range.mpr hm)
  rw [zero_add,(driftStart k).1,sub_zero] at b
  rw [freshBudget]
  linarith [sq_pos_of_ne_zero h,sq_nonneg (drift k m)]
end WardShell
