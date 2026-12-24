import ShellMass
import Bridge
open Real Filter MeasureTheory NavierStokes NavierStokes.ProblemStatement
open scoped Topology
namespace WardShell

theorem heightBound (t q d z e : ℝ) (ht : 0 < t) (hd : 1/4 ≤ d)
    (hz : z = q ^ d * e) (hs : |z| ≤ (t/2) ^ d)
    (he : q * (1 - e ^ 2) ≤ t) : q ≤ 2*t := by
  by_contra! hq
  have qp : 0 < q := by linarith
  have ep : 1/2 < e^2 := by
    apply lt_of_mul_lt_mul_left _ qp.le
    linarith
  have k : 2 ≤ ((4:ℝ)^d)^2 := by
    calc
      (2:ℝ) = 4 ^ ((1:ℝ)/2) := by rw [← Real.sqrt_eq_rpow, show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ 4 ^ (d * (↑(2:ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = _ := Real.rpow_mul_natCast (by norm_num) d 2
  have a : (4:ℝ)^d * (t/2)^d ≤ q^d := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity : 0 ≤ t/2)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have b : 2*((t/2)^d)^2 ≤ (q^d)^2 := by
    have j := pow_le_pow_left₀ (by positivity) a 2
    rw [mul_pow] at j
    exact (mul_le_mul_of_nonneg_right k (sq_nonneg _)).trans j
  have c := pow_le_pow_left₀ (abs_nonneg z) hs 2
  rw [sq_abs, hz, mul_pow] at c
  nlinarith [mul_lt_mul_of_pos_left ep (show 0 < (q^d)^2 by positivity)]

theorem massNear (u v A D : VelocityField) (c h X Q a b : ℝ)
    (hp : 0 < h) (hh : h < 1/100) (hx : 0 < X) (hq : 0 < Q)
    (ha : 0 < a) (hb : a < b) (far : 4*X < a^2)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (ex : exteriorOA h Q X c A D) (loc : agreeOA u v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t),
      actualMass (pullOA u) h a b z.1 z.2 = modelMass (2^((1:ℝ)/2+h)*c) h a b z.1 z.2 := by
  obtain ⟨S,op,zS,eq⟩ := loc
  have opS := op.preimage toContinuous
  have zero : (0:Point3) ∈ toOA ⁻¹' S := by
    change toOA 0 ∈ S
    simpa [toOA] using zS
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (opS.mem_nhds zero)
  have early : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1/4 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4) : Set.Iio (1/4:ℝ) ∈ 𝓝 (0:ℝ)) |> fun m =>
      mem_of_superset (mem_nhdsWithin_of_mem_nhds m) (fun _ h => h)
  filter_upwards [eventuallySmall h Q ε ε b hh hq he he, early] with t small tt
  obtain ⟨ht,small,rad,ax⟩ := small
  have wp : ContinuousAt (width h) t :=
    (show ContinuousAt (fun y : ℝ => y/2) t by fun_prop).rpow_const (Or.inl (by positivity))
  have smallNear : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t),
      0 < z.1 ∧ 0 < z.2 ∧ z.1 < 1/4 ∧ 2*max z.1 z.2 < Q ∧
      4*X*max z.1 z.2 < a^2*z.2 ∧ b*√z.2 < ε ∧ width h z.2 < ε := by
    have ff : ContinuousAt (fun z : ℝ × ℝ => 4*X*max z.1 z.2) (t,t) := by fun_prop
    have gg : ContinuousAt (fun z : ℝ × ℝ => a^2*z.2) (t,t) := by fun_prop
    have ss : ContinuousAt (fun z : ℝ × ℝ => 2*max z.1 z.2) (t,t) := by fun_prop
    have rr : ContinuousAt (fun z : ℝ × ℝ => b*√z.2) (t,t) := by fun_prop
    have w := wp.comp (f := fun z : ℝ × ℝ => z.2) (x := (t,t)) continuousAt_snd
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds ht),
      continuousAt_snd.eventually (lt_mem_nhds ht),continuousAt_fst.eventually (gt_mem_nhds tt),
      ss.eventually (gt_mem_nhds (by simpa using small : 2*max t t < Q)),
      ff.eventually_lt gg (by simpa using mul_lt_mul_of_pos_right far ht),
      rr.eventually (gt_mem_nhds rad), w.eventually (gt_mem_nhds ax)] with y f g k m v r z
    exact ⟨f,g,k,m,v,r,z⟩
  filter_upwards [smallNear] with z hz
  rcases z with ⟨t₁,u₁⟩
  dsimp only at hz
  obtain ⟨ht₁,hu₁,tt₁,small₁,far₁,rad₁,ax₁⟩ := hz
  refine physicalMass _ _ _ _ _ _ _ hp ha hb ht₁ hu₁ ?_
  intro p hpS
  let q := scaleOA h t₁
  have co : coordinates q h t₁ := coordsOA h t₁ hp hh ht₁
  obtain ⟨qp,e,ze,te⟩ := co.2 p.2
  have high : |p.2| ≤ width h (max t₁ u₁) :=
    hpS.2.2.trans (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)) (by linarith))
  have qm := heightBound (max t₁ u₁) (q p.2) ((1:ℝ)/2-h) p.2 e
    (lt_of_lt_of_le ht₁ (le_max_left _ _)) (by linarith) ze high
    (by rw [← te]; exact le_max_left _ _)
  have rp : 0 < radiusXY p.1 := lt_of_lt_of_le (by positivity) hpS.1
  have low : a^2*u₁ ≤ (radiusXY p.1)^2 := by
    simpa only [mul_pow, Real.sq_sqrt hu₁.le] using pow_le_pow_left₀ (by positivity) hpS.1 2
  have out : X*(2*q p.2) < (radiusXY p.1)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left qm hx.le]
  have cr : ContinuousAt (fun w : Point3 => radiusXY w.1) p := by unfold radiusXY; fun_prop
  have cq : ContinuousAt (fun w : Point3 => q w.2) p := co.1.continuousAt.comp (f := Prod.snd) continuousAt_snd
  have ps : p ∈ toOA ⁻¹' S := by
    apply ball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, max_lt_iff]
    have rr := hpS.2.1.trans_lt rad₁
    have sr : radiusXY p.1 ^ 2 = p.1.1^2 + p.1.2^2 :=
      Real.sq_sqrt (by positivity)
    refine ⟨⟨?_,?_⟩,hpS.2.2.trans_lt ax₁⟩
    · exact lt_of_le_of_lt (by nlinarith [sq_abs p.1.1,sq_nonneg p.1.2]) rr
    · exact lt_of_le_of_lt (by nlinarith [sq_abs p.1.2,sq_nonneg p.1.1]) rr
  have cm : ContinuousAt (fun w : Point3 => X*(2*q w.2)) p :=
    continuousAt_const.mul (continuousAt_const.mul cq)
  have near : ∀ᶠ w in 𝓝 p, A (1-t₁,toOA w) = 0 ∧
      D (1-t₁,toOA w) = heatVec c h (1-t₁,toOA w) ∧ 0 < radiusXY w.1 := by
    filter_upwards [continuousAt_const.eventually_lt cr rp,
      cq.eventually_lt continuousAt_const (qm.trans_lt small₁), cm.eventually_lt (cr.pow 2) out]
      with w hw qw ow
    have e := ex (1-t₁,toOA w) (by dsimp; linarith) (by rw [scaleAt]; exact qw)
      (by dsimp only; rw [energyAt,scaleAt,← div_mul_eq_div_div]
          exact ((lt_div_iff₀ (mul_pos (by norm_num) (co.2 w.2).1)).mpr ow).le)
      (by dsimp only; rw [energyAt]; positivity)
    exact ⟨e.1,e.2,hw⟩
  filter_upwards [eventually_eventually_nhds.mpr near, opS.mem_nhds ps] with w hw ws
  have l : Tendsto fromOA (𝓝 (toOA w)) (𝓝 w) := by
    simpa only [spaceOA] using fromContinuous.tendsto (toOA w)
  have vanish : (fun y => A (1-t₁,y)) =ᶠ[𝓝 (toOA w)] (fun _ => (0:Space)) := by
    filter_upwards [l.eventually hw] with y hy
    simpa only [invOA] using hy.1
  have curl0 : SpatialCurl.spatialCurl A (1-t₁,toOA w) = 0 :=
    (SpatialCurl.curl_eq_of_eventuallyEq vanish).trans (by simp [SpatialCurl.curl])
  unfold pullOA
  rw [eq (1-t₁) ⟨by linarith,by linarith⟩ _ ws, dec _ (by dsimp; linarith),
    curl0,zero_add, hw.self_of_nhds.2.1,velocityAt _ _ _ _ hw.self_of_nhds.2.2]

  rfl
end WardShell
