import Forecast
namespace WardShell

noncomputable def margin (b w d q c x : ℝ) :=
  (2*b+w*d^2)*q^2 - w*(x-c-q*d)^2
noncomputable def posN (k m : ℕ) : ℝ := (k:ℝ)+m+1
noncomputable def oldBound (k m : ℕ) (x : ℝ) :=
  margin (block k m) 1 (stepH (k+m)) (posN k m*(posN k m+1))
    (posN k m-thetaSum (k+m)) x
noncomputable def resetBound (k m : ℕ) (x : ℝ) :=
  margin (control k m) (ratioW k m) (drift k m) (posN k m*((m:ℝ)+2))
    (1-2*posN k m*m*drift k m) x

theorem squareMargin (b w d q c x z : ℝ) (e : 2*q*z=x-c) :
    margin b w d q c x = 2*q^2*(b+w*gain d z) := by
  unfold margin gain
  rw [show x-c-q*d=2*q*z-q*d by rw [e]]
  ring
theorem oldExact (k m : ℕ) (x : ℝ) :
    oldBound k m x < 0 ↔ block k m + gain (stepH (k+m)) (nextH k m x) < 0 := by
  have h : 0 < posN k m := by unfold posN; positivity
  have e : 2*(posN k m*(posN k m+1))*nextH k m x =
      x-(posN k m-thetaSum (k+m)) := by
    unfold nextH posN
    rw [show (k:ℝ)+m+1+1=k+m+2 by ring]
    field_simp <;> ring
  unfold oldBound
  rw [squareMargin _ _ _ _ _ _ _ e,one_mul]
  constructor
  · intro t
    exact lt_of_not_ge (fun hge => (not_lt_of_ge (mul_nonneg (by positivity) hge)) t)
  · exact mul_neg_of_pos_of_neg (by positivity)
theorem resetExact (k m : ℕ) (x : ℝ) :
    0 < resetBound k m x ↔
      0 < control k m + ratioW k m * gain (drift k m) (nextD k m x) := by
  have h : 0 < posN k m := by unfold posN; positivity
  have e : 2*(posN k m*((m:ℝ)+2))*nextD k m x =
      x-(1-2*posN k m*m*drift k m) := by
    unfold nextD posN
    field_simp <;> ring
  unfold resetBound
  rw [squareMargin _ _ _ _ _ _ _ e]
  exact mul_pos_iff_of_pos_left (by positivity)
theorem beforePrime (k m : ℕ) (p : (k+m+1).Prime) :
    reversedAt k (m+1) ↔
    oldBound k m (Real.log (posN k m)) < 0 ∧ 0 < resetBound k m (Real.log (posN k m)) := by
  rw [exactBranch,oldExact,resetExact]
  simp [signal,primeWeight,p,posN]
theorem compositeStep (k m : ℕ) (h : ¬ (k+m+1).Prime) :
    ((m:ℝ)+2)*(-drift k (m+1)) =
    (m:ℝ)*(-drift k m)+1/(2*posN k m) := by
  have t := stepRec k m
  rw [show primeWeight (k+m+1)=0 by simp [primeWeight,h]] at t
  unfold posN
  linear_combination -t
theorem compositeBounds (k m : ℕ)
    (run : ∀ i : ℕ, i ≤ m → ¬ (k+i+1).Prime) :
    1/(4*posN k m) ≤ -drift k (m+1) ∧ -drift k (m+1) ≤ 1/(4*((k:ℝ)+1)) := by
  have frac (v : ℝ) : 1/(2*v) = 2*(1/(4*v)) := by ring
  induction m with
  | zero =>
    have t := compositeStep k 0 (run 0 le_rfl)
    rw [frac] at t
    simp only [posN,Nat.cast_zero,add_zero,zero_mul,zero_add] at t ⊢
    constructor <;> linarith
  | succ m ih =>
    obtain ⟨a,b⟩ := ih (fun i hi => run i (by omega))
    have t := compositeStep k (m+1) (run _ le_rfl)
    rw [frac] at t
    have p : 0 < ((m+1:ℕ):ℝ)+2 := by positivity
    have l : 1/(4*posN k (m+1)) ≤ 1/(4*posN k m) := by
      apply one_div_le_one_div_of_le
      · unfold posN; positivity
      · unfold posN; push_cast; linarith
    have u : 1/(4*posN k (m+1)) ≤ 1/(4*((k:ℝ)+1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      unfold posN; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have q := mul_le_mul_of_nonneg_left (l.trans a) (Nat.cast_nonneg (α := ℝ) (m+1))
    have r := mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) (m+1))
    constructor
    · apply le_of_mul_le_mul_left _ p
      rw [t]
      linarith
    · apply le_of_mul_le_mul_left _ p
      rw [t]
      linarith
end WardShell
