import Barrier
open Real
namespace WardShell

theorem thresholdStep (a l i : ℕ) (ha : 10001 ≤ a) (li : l < i)
    (first : 2*log ↑(a+l:ℕ) < (l:ℝ)) :
    2*log ↑(a+i:ℕ)+9/10 ≤ (i:ℝ) := by
  have step (j : ℕ) (h : 2*log ↑(a+j:ℕ) ≤ (j:ℝ)) :
      2*log ↑(a+(j+1):ℕ)+9/10 ≤ ↑(j+1:ℕ) := by
    let x : ℝ := ↑(a+j:ℕ)
    have p : 10000 ≤ x := by unfold x; exact_mod_cast (show 10000 ≤ a+j by omega)
    have q : 0 < x := by linarith
    have d := Real.log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
    rw [Real.log_div (by positivity) q.ne'] at d
    have u : (x+1)/x ≤ 21/20 := (div_le_iff₀ q).mpr (by linarith)
    rw [← Nat.add_assoc,Nat.cast_succ,Nat.cast_succ]
    change 2*log (x+1)+9/10 ≤ (j:ℝ)+1
    change 2*log x ≤ (j:ℝ) at h
    linarith
  have le : l+1 ≤ i := li
  clear li
  induction i,le using Nat.le_induction with
  | base => exact step l first.le
  | succ j hj ih => exact step j (by linarith)
theorem fromThresholds (a : ℕ) (ha : 10001 ≤ a)
    (lo : 19*↑(a-1:ℕ) ≤ 20*thetaSum (a-1)) (hi : 20*thetaSum (a-1) ≤ 21*↑(a-1:ℕ))
    (delay : ∀ j : ℕ, 0 < resetScore a j → 2*log ↑(a+j:ℕ) < (j:ℝ))
    (onward : ∀ j : ℕ, 2*log ↑(a+j:ℕ)+9/10 ≤ (j:ℝ) → 0 < resetScore a j) :
    noHole a := by
  apply joinEarly a ha lo hi
  · intro l hl
    exact startBarrier a l _ ha hi (delay l hl.2).le (sub_neg.mpr hl.1)
  · intro l i h e
    rcases h.eq_or_lt with rfl|u
    · exact e.2
    · exact onward i (thresholdStep a l i ha u (delay l e.2))
theorem smallFromCut (a j : ℕ) (h : late (thetaSum (a-1)) ((a+j:ℕ):ℝ))
    (b : settled a j)
    (checked : ∀ l i k : ℕ, l ≤ i → i ≤ k → k ≤ j →
        eligible a l → eligible a k → eligible a i) : noHole a := by
  intro l i k li ik hl hk
  by_cases ji : j ≤ i
  · exact Classical.byContradiction (fun bad => suffixShape a j h b i ji bad k ik hk)
  by_cases kj : k ≤ j
  · exact checked l i k li ik kj hl hk
  have w : eligible a j :=
    Classical.byContradiction (fun bad => suffixShape a j h b j le_rfl bad k (by omega) hk)
  exact checked l i j li (by omega) le_rfl hl w
end WardShell
