import Gain
open Real
namespace WardShell

theorem prefixHalf (a : ℕ) (ha : 10001 ≤ a) : 0 < unitB a (a/2) := by
  let p := a/8
  let r := a/2
  have hp : 1 ≤ p := by unfold p; omega
  have hr : 1 ≤ r := by unfold r; omega
  have pm : 8*(p:ℝ) ≤ a := by exact_mod_cast (show 8*p ≤ a by unfold p; omega)
  have rm : (a:ℝ) ≤ 2*r+1 := by exact_mod_cast (show a ≤ 2*r+1 by unfold r; omega)
  have big : (10001:ℝ) ≤ a := by exact_mod_cast ha
  have pa : 0 < a := by omega
  have l : 8/9 ≤ unitM a p := by
    apply le_trans _ (unitSandwich a p pa hp).1
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have u : unitM a r ≤ 79/100 := by
    have t := (unitSandwich a r pa hr).2.2
    by_contra! bad
    have g := mul_lt_mul_of_pos_left (show 1-unitM a r < 21/100 by linarith)
      (show 0 < 3*((a:ℝ)+r) by positivity)
    linarith
  have g := longGain a p r pa hp (by unfold p; omega) (by unfold p r; omega) (by unfold r; omega)
  have d := mul_le_mul_of_nonneg_left (sub_le_sub l u) (show 0 ≤ (a:ℝ)/10 by positivity)
  change 0 < unitB a r
  linarith only [g,d,big,prefixMin a p pa hp]
theorem prefixBeyond (a j : ℕ) (ha : 10001 ≤ a) (hj : a/2 ≤ j) :
    0 < baseSum a j := by
  induction j,hj using Nat.le_induction with
  | base =>
    have g := prefixHalf a ha
    unfold unitB at g
    exact pos_of_mul_pos_right g (by positivity)
  | succ j hj ih =>
    have h : 0 < a := by omega
    have w : 0 ≤ mag a (j+1) := le_trans (by positivity) (magLower a (j+1) h (by omega))
    rw [baseStep a j]
    apply add_pos_of_pos_of_nonneg ih
    apply mul_nonneg _ (sub_nonneg.mpr (magFalls a j h (by omega)))
    exact mul_nonneg (by positivity) w
theorem sufficientDelay (a j : ℕ) (ha : 10001 ≤ a)
    (on : 2*log ↑(a+j:ℕ)+9/10 ≤ (j:ℝ)) : 0 < resetScore a j := by
  have p : 0 < a := by omega
  have b : 10000 ≤ (a:ℝ)+j := by exact_mod_cast (show 10000 ≤ a+j by omega)
  rw [Nat.cast_add] at on
  obtain ⟨l,u⟩ := largeLogs _ b
  have h : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  by_cases r : 2*j ≤ a
  · obtain ⟨lo,hi⟩ := scaleSpeed a j ha h
    have g := gainEnough _ _ _ _ _ (show (10001:ℝ) ≤ a by exact_mod_cast ha) (Nat.cast_nonneg j)
      l u (cubeLog _ b) on (by exact_mod_cast r) (unitSandwich a j p h).1 lo hi
    have y := scaledScore a j p
    apply pos_of_mul_pos_right _ (show 0 ≤ 16*(a:ℝ)^3 by positivity)
    linarith only [g,y,prefixMin a j p h]
  · have m := magLower a j p h
    unfold mag at m
    apply resetPass
    refine ⟨p,by linarith,by linarith,?_,prefixBeyond a j ha (by omega)⟩
    rw [neg_div]
    linarith
theorem largeConnected (a : ℕ) (ha : 10001 ≤ a)
    (lo : 19*↑(a-1:ℕ) ≤ 20*thetaSum (a-1)) (hi : 20*thetaSum (a-1) ≤ 21*↑(a-1:ℕ)) :
    noHole a :=
  fromThresholds a ha lo hi (fun j => necessaryDelay a j ha) (fun j => sufficientDelay a j ha)
theorem noReentry (a : ℕ) (ha : 10001 ≤ a)
    (lo : 19*↑(a-1:ℕ) ≤ 20*thetaSum (a-1)) (hi : 20*thetaSum (a-1) ≤ 21*↑(a-1:ℕ))
    (l i : ℕ) (li : l ≤ i) (pass : eligible a l) (fail : ¬ eligible a i) :
    ∀ k : ℕ, i ≤ k → ¬ eligible a k := by
  intro k ik hk
  exact fail (largeConnected a ha lo hi l i k li ik pass hk)
end WardShell
