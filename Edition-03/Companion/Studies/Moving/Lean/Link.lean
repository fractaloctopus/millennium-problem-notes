import Bridge
open Real Filter MeasureTheory NavierStokes NavierStokes.ProblemStatement
open scoped Topology
namespace WardShell

theorem lateOA (u v A D : VelocityField) (c h X Q a b : ℝ)
    (hp : 0 < h) (hh : h < 1/100) (hx : 0 < X) (hq : 0 < Q)
    (ha : 0 < a) (far : 4*X < a^2)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (ex : exteriorOA h Q X c A D) (loc : agreeOA u v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p : Point3, closedShell h t a b p →
      pullOA u t =ᶠ[𝓝 p] swirl3 (profile3 c h t) := by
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
  intro p hpS
  let q := scaleOA h t
  have co : coordinates q h t := coordsOA h t hp hh ht
  obtain ⟨qp,e,ze,te⟩ := co.2 p.2
  have qm := fullHeight t (q p.2) ((1:ℝ)/2-h) p.2 e ht (by linarith) ze hpS.2.2 te
  have rp : 0 < radiusXY p.1 := lt_of_lt_of_le (by positivity) hpS.1
  have low : a^2*t ≤ (radiusXY p.1)^2 := by
    simpa only [mul_pow, Real.sq_sqrt ht.le] using pow_le_pow_left₀ (by positivity) hpS.1 2
  have out := (lt_div_iff₀ (by positivity : 0 < 2*q p.2)).mp
    (outside t (q p.2) _ a X ht qp hx qm far low)
  have cr : ContinuousAt (fun w : Point3 => radiusXY w.1) p := by unfold radiusXY; fun_prop
  have cq : ContinuousAt (fun w : Point3 => q w.2) p := co.1.continuousAt.comp (f := Prod.snd) continuousAt_snd
  have ps : p ∈ toOA ⁻¹' S := by
    apply ball
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, max_lt_iff]
    have rr := hpS.2.1.trans_lt rad
    have sr : radiusXY p.1 ^ 2 = p.1.1^2 + p.1.2^2 :=
      Real.sq_sqrt (by positivity)
    refine ⟨⟨?_,?_⟩,hpS.2.2.trans_lt ax⟩
    · exact lt_of_le_of_lt (by nlinarith [sq_abs p.1.1,sq_nonneg p.1.2]) rr
    · exact lt_of_le_of_lt (by nlinarith [sq_abs p.1.2,sq_nonneg p.1.1]) rr
  have cm : ContinuousAt (fun w : Point3 => X*(2*q w.2)) p :=
    continuousAt_const.mul (continuousAt_const.mul cq)
  have near : ∀ᶠ w in 𝓝 p, A (1-t,toOA w) = 0 ∧
      D (1-t,toOA w) = heatVec c h (1-t,toOA w) ∧ 0 < radiusXY w.1 := by
    filter_upwards [continuousAt_const.eventually_lt cr rp,
      cq.eventually_lt continuousAt_const (qm.trans_lt small), cm.eventually_lt (cr.pow 2) out]
      with w hw qw ow
    have e := ex (1-t,toOA w) (by dsimp; linarith) (by rw [scaleAt]; exact qw)
      (by dsimp only; rw [energyAt,scaleAt,← div_mul_eq_div_div]
          exact ((lt_div_iff₀ (mul_pos (by norm_num) (co.2 w.2).1)).mpr ow).le)
      (by dsimp only; rw [energyAt]; positivity)
    exact ⟨e.1,e.2,hw⟩
  filter_upwards [eventually_eventually_nhds.mpr near, opS.mem_nhds ps] with w hw ws
  have l : Tendsto fromOA (𝓝 (toOA w)) (𝓝 w) := by
    simpa only [spaceOA] using fromContinuous.tendsto (toOA w)
  have vanish : (fun y => A (1-t,y)) =ᶠ[𝓝 (toOA w)] (fun _ => (0:Space)) := by
    filter_upwards [l.eventually hw] with y hy
    simpa only [invOA] using hy.1
  have curl0 : SpatialCurl.spatialCurl A (1-t,toOA w) = 0 :=
    (SpatialCurl.curl_eq_of_eventuallyEq vanish).trans (by simp [SpatialCurl.curl])
  unfold pullOA
  rw [eq (1-t) ⟨by linarith,by linarith⟩ _ ws, dec _ (by dsimp; linarith),
    curl0,zero_add, hw.self_of_nhds.2.1,velocityAt _ _ _ _ hw.self_of_nhds.2.2]

theorem limitOA (u v A D : VelocityField) (c h X Q a b : ℝ)
    (hp : 0 < h) (hh : h < 1/100) (hx : 0 < X) (hq : 0 < Q)
    (ha : 0 < a) (far : 4*X < a^2)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (ex : exteriorOA h Q X c A D) (loc : agreeOA u v) (hc : 0 < c) (hb : a < b)
    (smooth : ∀ᶠ t in 𝓝[>] (0:ℝ), Continuous (curl3 (pullOA u t)) ∧ HasCompactSupport (pullOA u t)) :
    Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop := by
  apply regularLimit (2^((1:ℝ)/2+h)*c) h a b (2*(1/2:ℝ)^((1:ℝ)/2-h))
    (fun t => vortSq (pullOA u t)) (by positivity) hp ha hb (by positivity)
  filter_upwards [lateOA u v A D c h X Q a b hp hh hx hq ha far dec ex loc,
    smooth, self_mem_nhdsWithin] with t agree hs ht
  change 0 < t at ht
  refine ⟨-width h t,width h t,?_,finiteVorticity _ hs.1 hs.2,?_,?_⟩
  · unfold width
    rw [show t/2 = (1/2:ℝ)*t by ring, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) ht.le]
    ring
  · intro p
    unfold vortSq
    positivity
  · intro p hmem
    have r : radiusXY p.1 ∈ Set.Ioc (a*Real.sqrt t) (b*Real.sqrt t) := hmem.1
    have z : p.2 ∈ Set.Ioc (-width h t) (width h t) := hmem.2
    exact (localCurls _ _ p (agree p ⟨r.1.le,r.2,abs_le.mpr ⟨z.1.le,z.2⟩⟩)).2.2.2
end WardShell
