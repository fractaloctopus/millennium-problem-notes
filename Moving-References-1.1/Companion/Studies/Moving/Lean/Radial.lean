import Bridge
open Real Filter NavierStokes
open scoped Topology
namespace WardShell
noncomputable def dq (h z : ℝ) := -h*(1+h)*heat (h+1) z
noncomputable def ddq (h z : ℝ) := -h*(1+h)*dq (h+1) z
noncomputable def gap (h z : ℝ) := h*heat h z + z*dq h z
noncomputable def gapD (h z : ℝ) := (h+1)*dq h z + z*ddq h z
noncomputable def omegaR (B h t s : ℝ) :=
  -2*B * s^(-(h+1)) * gap h (4*t/s)
noncomputable def fluxR (B h t s : ℝ) :=
  -2*B * s^(-(h+1)) * dq h (4*t/s)
noncomputable def rateR (B h t s : ℝ) :=
  8*B * s^(-(h+1)) * gapD h (4*t/s) / s

theorem dqDiff (h z : ℝ) (hp : 0 < h) (hz : 0 < z) :
    HasDerivAt (dq h) (ddq h z) z :=
  (heatDerivative (h+1) z (by linarith) hz).const_mul (-h*(1+h))

theorem gapDiff (h z : ℝ) (hp : 0 < h) (hz : 0 < z) :
    HasDerivAt (gap h) (gapD h z) z := by
  have d : HasDerivAt (heat h) (dq h z) z := heatDerivative h z hp hz
  convert (d.const_mul h).add ((hasDerivAt_id' z).mul (dqDiff h z hp hz)) using 1
  all_goals try rfl
  unfold gapD
  ring

theorem gapPos (h z : ℝ) (hp : 0 < h) (hz : 0 < z) : 0 < gap h z := by
  have a : 1 < 1+h := by linarith
  have e : RadialHeatProfile.profile (1+h) = heat h := funext (profileOA h)
  have m := (div_lt_iff₀ (RadialHeatProfile.profile_pos a hz.le)).mp
    (RadialHeatProfile.profile_logSlope_lt a hz)
  rw [e, (heatDerivative h z hp hz).deriv] at m
  unfold gap dq
  linarith

theorem gapNeg (h z : ℝ) (hp : 0 < h) (hz : 0 < z) : gapD h z < 0 := by
  have e : gapD h z = -h*(1+h)*gap (h+1) z := by
    unfold gapD ddq gap dq
    ring
  rw [e]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith))
    (gapPos _ z (by linarith) hz)

theorem gapODE (h z : ℝ) (hp : 0 < h) (hz : 0 < z) :
    (h+1)*gap h z + z*gapD h z = -dq h z := by
  have m := RadialHeatProfile.profile_ode (show 1 < 1+h by linarith) hz
  have e : RadialHeatProfile.profile (1+h) = heat h := funext (profileOA h)
  have near : deriv (heat h) =ᶠ[𝓝 z] dq h := by
    filter_upwards [lt_mem_nhds hz] with w hw
    exact (heatDerivative h w hp hw).deriv
  rw [e, show (2:ℕ) = 1+1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
    near.deriv_eq, (dqDiff h z hp hz).deriv, near.eq_of_nhds] at m
  unfold gap gapD
  linear_combination m

theorem radialSign (B h t s : ℝ) (hb : 0 < B) (hp : 0 < h) (ht : 0 < t) (hs : 0 < s) :
    omegaR B h t s < 0 ∧ rateR B h t s < 0 := by
  have hz : 0 < 4*t/s := by positivity
  constructor
  · exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hb) (by positivity))
      (gapPos h _ hp hz)
  · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (gapNeg h _ hp hz)) hs

theorem radialTime (B h t s : ℝ) (hp : 0 < h) (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun u => omegaR B h (1-u) s) (rateR B h t s) (1-t) := by
  have z := (((hasDerivAt_id' (1-t)).const_sub 1).const_mul 4).div_const s
  have d := (gapDiff h (4*(1-(1-t))/s) hp (by rw [sub_sub_cancel]; positivity)).comp
    (h := fun u : ℝ => 4*(1-u)/s) (1-t) z
  convert d.const_mul (-2*B*s^(-(h+1))) using 1
  all_goals try rfl
  unfold rateR
  rw [sub_sub_cancel]
  ring

theorem powerSlope (k s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun x : ℝ => x^k) (k*s^k/s) s := by
  convert (hasDerivAt_id' s).rpow_const (p := k) (Or.inl hs.ne') using 1
  rw [Real.rpow_sub_one hs.ne']
  ring

theorem radialSpace (B h t s : ℝ) (hp : 0 < h) (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (omegaR B h t) (fluxR B h t s / s) s ∧
    HasDerivAt (fluxR B h t) (rateR B h t s / 4) s := by
  have hz : 0 < 4*t/s := by positivity
  have dz := (hasDerivAt_const s (4*t)).div (hasDerivAt_id' s) hs.ne'
  have d := (powerSlope (-(h+1)) s hs).const_mul (-2*B)
  constructor
  · convert d.mul ((gapDiff h _ hp hz).comp (h := fun x => 4*t/x) s dz) using 1
    all_goals try rfl
    unfold fluxR
    have e := gapODE h _ hp hz
    rw [show dq h (4*t/s) = -((h+1)*gap h (4*t/s) + 4*t/s*gapD h (4*t/s)) by linarith]
    simp only [Function.comp_apply]
    field_simp
    <;> ring
  · convert d.mul ((dqDiff h _ hp hz).comp (h := fun x => 4*t/x) s dz) using 1
    all_goals try rfl
    unfold rateR gapD
    simp only [Function.comp_apply]
    field_simp
    <;> ring

theorem radialCurl (B h t x y : ℝ) (hp : 0 < h) (ht : 0 < t) (hs : 0 < x^2+y^2) :
    curlZ (swirlG B h t) x y = omegaR B h t (x^2+y^2) := by
  let s := x^2+y^2
  have sp : 0 < s := hs
  have hz : 0 < 4*t/s := by positivity
  have dz := (hasDerivAt_const s (4*t)).div (hasDerivAt_id' s) sp.ne'
  have q : HasDerivAt (heat h) (dq h (4*t/s)) (4*t/s) := heatDerivative h _ hp hz
  have f := (((powerSlope (-h) s sp).const_mul B).mul
    (q.comp (h := fun u => 4*t/u) s dz)).div (hasDerivAt_id' s) sp.ne'
  change HasDerivAt (swirlG B h t) _ s at f
  rw [cartesian _ _ _ f.differentiableAt]
  change 2*swirlG B h t s + 2*s*deriv (swirlG B h t) s = omegaR B h t s
  unfold omegaR gap
  rw [f.deriv, show -(h+1) = -h-1 by ring, Real.rpow_sub_one sp.ne']
  simp only [swirlG, Pi.mul_apply, Function.comp_apply]
  field_simp
  <;> ring
end WardShell
