import Permanent
open Real
namespace WardShell

def settled (a j : ℕ) : Prop :=
  0 < a ∧ 8 ≤ (a:ℝ)+j ∧ 2*log ((a:ℝ)+j) ≤ j ∧
  (zeroState a j).1 ≤ -1/(4*((a:ℝ)+j)) ∧ 0 < (zeroState a j).2

theorem automaticLate (t x : ℝ) (hx : 8 ≤ x) (ht : 6*t ≤ x) : late t x :=
  ⟨hx,by linarith [(logWindow x hx).2]⟩
theorem resetPass (a j : ℕ) (h : settled a j) : 0 < resetScore a j := by
  obtain ⟨ha,n,hj,d,b⟩ := h
  have p : 0 < (a:ℝ)+j := by linarith
  unfold resetScore
  dsimp only
  apply add_pos_of_pos_of_nonneg b
  apply arrivalSafe _ _ _ _ _ _ p d (by positivity) (by positivity)
    (logWindow _ n).1 hj
  field_simp
theorem settledNext (a j : ℕ) (h : settled a j) : settled a (j+1) := by
  obtain ⟨ha,n,hj,d,b⟩ := h
  have p : 0 < (a:ℝ)+j := by linarith
  have u : ((j:ℝ)+2)/(a+(j:ℝ)+1) ≤ 1 := by
    have t : (1:ℝ) ≤ a := by exact_mod_cast ha
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  let z := ((j:ℝ)*(zeroState a j).1-1/(2*((a:ℝ)+j)))/(j+2)
  have e : ((j:ℝ)+2)*z = (j:ℝ)*(zeroState a j).1-1/(2*((a:ℝ)+j)) := by
    unfold z
    field_simp
  have s := zeroMove _ _ _ _ p d (by positivity) u _ (by positivity) e
  unfold settled
  rw [Nat.cast_succ,← add_assoc,zeroState]
  refine ⟨ha, by linarith,by linarith [(logIncrement _ n).2],?_,add_pos_of_pos_of_nonneg b s.2.2.1⟩
  apply s.2.1.trans
  rw [neg_div,neg_div]
  exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith))
theorem suffixShape (a j : ℕ)
    (h : late (thetaSum (a-1)) ((a+j:ℕ):ℝ)) (b : settled a j) :
    ∀ i : ℕ, j ≤ i → ¬ eligible a i → ∀ k : ℕ, i ≤ k → ¬ eligible a k := by
  intro i hi
  have s : late (thetaSum (a-1)) ((a+i:ℕ):ℝ) ∧ settled a i := by
    induction i, hi using Nat.le_induction with
    | base => exact ⟨h,b⟩
    | succ r hr ih =>
      refine ⟨?_,settledNext _ _ ih.2⟩
      rw [← Nat.add_assoc,Nat.cast_succ]
      exact lateNext _ _ ih.1
  intro bad
  apply permanentExit _ _ s.1
  exact sub_nonneg.mpr (le_of_not_gt (fun lt => bad ⟨lt,resetPass _ _ s.2⟩))
end WardShell
