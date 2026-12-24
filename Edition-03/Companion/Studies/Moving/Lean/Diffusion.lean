import Cartesian
import Combined
import Bridge
open Real Filter MeasureTheory NavierStokes NavierStokes.ProblemStatement
open scoped Topology
open NavierStokes.CorrectionInitialization
namespace WardShell

theorem temporalOA (u v A D : VelocityField) (c h X Q a b : ℝ)
    (hp : 0 < h) (hh : h < 1/100) (hx : 0 < X) (hq : 0 < Q)
    (ha : 0 < a) (far : 4*X < a^2)
    (dec : ∀ w : SpaceTime, w.1 < 1 → v w = SpatialCurl.spatialCurl A w + D w)
    (ex : exteriorOA h Q X c A D) (loc : agreeOA u v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ p : Point3, closedShell h t a b p →
      ∀ᶠ s in 𝓝 t, pullOA u s =ᶠ[𝓝 p] swirl3 (profile3 c h s) := by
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
  have ct : ContinuousAt (fun s => scaleOA h s p.2) t :=
    (SimilarityCoordinates.coordinateQ_smooth (show 0 < 2*h by linarith)
      (show 2*h < 1 by linarith) (p := (t,p.2)) ht).continuousAt.comp
      (f := fun s : ℝ => (s,p.2)) (by fun_prop)
  have cx : ContinuousAt (fun s => X*(2*scaleOA h s p.2)) t :=
    continuousAt_const.mul (continuousAt_const.mul ct)
  filter_upwards [lt_mem_nhds ht,gt_mem_nhds tt,
    ct.eventually_lt continuousAt_const (qm.trans_lt small),
    cx.eventually_lt continuousAt_const out] with u₀ ht₀ tt₀ qw₀ ow₀
  change 0 < u₀ at ht₀
  change u₀ < 1/4 at tt₀
  let q₀ := scaleOA h u₀
  have co₀ : coordinates q₀ h u₀ := coordsOA h u₀ hp hh ht₀
  have cq₀ : ContinuousAt (fun w : Point3 => q₀ w.2) p :=
    co₀.1.continuousAt.comp (f := Prod.snd) continuousAt_snd
  have cm₀ : ContinuousAt (fun w : Point3 => X*(2*q₀ w.2)) p :=
    continuousAt_const.mul (continuousAt_const.mul cq₀)
  have near : ∀ᶠ w in 𝓝 p, A (1-u₀,toOA w) = 0 ∧
      D (1-u₀,toOA w) = heatVec c h (1-u₀,toOA w) ∧ 0 < radiusXY w.1 := by
    filter_upwards [continuousAt_const.eventually_lt cr rp,
      cq₀.eventually_lt continuousAt_const qw₀, cm₀.eventually_lt (cr.pow 2) ow₀]
      with w hw qw ow
    have e := ex (1-u₀,toOA w) (by dsimp; linarith) (by rw [scaleAt]; exact qw)
      (by dsimp only; rw [energyAt,scaleAt,← div_mul_eq_div_div]
          exact ((lt_div_iff₀ (mul_pos (by norm_num) (co₀.2 w.2).1)).mpr ow).le)
      (by dsimp only; rw [energyAt]; positivity)
    exact ⟨e.1,e.2,hw⟩
  filter_upwards [eventually_eventually_nhds.mpr near, opS.mem_nhds ps] with w hw ws
  have l : Tendsto fromOA (𝓝 (toOA w)) (𝓝 w) := by
    simpa only [spaceOA] using fromContinuous.tendsto (toOA w)
  have vanish : (fun y => A (1-u₀,y)) =ᶠ[𝓝 (toOA w)] (fun _ => (0:Space)) := by
    filter_upwards [l.eventually hw] with y hy
    simpa only [invOA] using hy.1
  have curl0 : SpatialCurl.spatialCurl A (1-u₀,toOA w) = 0 :=
    (SpatialCurl.curl_eq_of_eventuallyEq vanish).trans (by simp [SpatialCurl.curl])
  unfold pullOA
  rw [eq (1-u₀) ⟨by linarith,by linarith⟩ _ ws, dec _ (by dsimp; linarith),
    curl0,zero_add, hw.self_of_nhds.2.1,velocityAt _ _ _ _ hw.self_of_nhds.2.2]

theorem selectedDiffusion :
    ∃ a : ℕ → ℕ, ∃ f : VelocityField,
      let u := R3CompactCandidate.velocity (LocalScheduleWitness.potentialSum a)
        (LocalScheduleWitness.directSum a)
      let p := R3CompactCandidate.pressure (LocalScheduleWitness.pressureSum a)
      let C := BaseExterior.nominalHeatNormalization ActualPrimary.nominal
      NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f SpatialLocalization.supportCylinder ∧
      LocalPaper.Properties ActualPrimary.h (LocalPaperDomain.qstar a) LocalPaperDomain.innerEdge
        LocalPaperDomain.outerEdge C (LocalPotentialRebundle.potential a)
        (LocalPotentialRebundle.direct a) (LocalAngularGrowth.selectedRawVelocity a)
        (LocalPotentialRebundle.pressure a) ∧
      0 < C ∧ Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop ∧
      ∀ a₀ b : ℝ, 0 < a₀ → a₀ < b → 4*LocalPaperDomain.outerEdge < a₀^2 →
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : Point3, closedShell ActualPrimary.h t a₀ b x →
          DifferentiableAt ℝ (pullOA u t) x ∧
          fderiv ℝ (pullOA u t) x (curl3 (pullOA u t) x) = 0 ∧
          stretchingDensity (pullOA u t) x = 0 ∧
          let w := axialField (pullOA u t) x
          let L := lap3 (axialField (pullOA u t)) x
          w < 0 ∧ L < 0 ∧
          HasDerivAt (fun v => axialField (pullOA u (1-v)) x) L (1-t) ∧
          HasDerivAt (fun v => vortSq (pullOA u (1-v)) x) (2*w*L) (1-t) ∧
          0 < 2*w*L := by
  obtain ⟨a, f, hc, data, sign, growth, noStretch⟩ := selectedNoStretch
  refine ⟨a, f, hc, data, sign, growth, ?_⟩
  intro r b hr hb far
  have loc : agreeOA (R3CompactCandidate.velocity (LocalScheduleWitness.potentialSum a)
      (LocalScheduleWitness.directSum a)) (LocalAngularGrowth.selectedRawVelocity a) := by
    refine ⟨SpatialLocalization.plateau, SpatialLocalization.isOpen_plateau,
      SpatialLocalization.zero_mem_plateau, ?_⟩
    intro t ht x hx
    exact LocalAngularGrowth.localized_eq_raw ht.1 hx
  have ext : exteriorOA ActualPrimary.h (LocalPaperDomain.qstar a)
      LocalPaperDomain.outerEdge (BaseExterior.nominalHeatNormalization ActualPrimary.nominal)
      (LocalPotentialRebundle.potential a) (LocalPotentialRebundle.direct a) := by
    intro w ht hq hx _
    exact ⟨(data.exterior w ht hq hx).1, (data.exterior_radial_form ht hq hx).2.1⟩
  have late := temporalOA _ _ _ _ _ _ _ _ r b data.exponent_small.1 data.exponent_small.2
    (data.edges_ordered.1.trans data.edges_ordered.2) data.scale_positive hr far
    data.decomposition ext loc
  filter_upwards [late,noStretch r b hr hb far,self_mem_nhdsWithin] with t agree ns ht
  change 0 < t at ht
  intro x hx
  obtain ⟨d,vec,scalar⟩ := ns x hx
  have rad : 0 < radiusXY x.1 := lt_of_lt_of_le (by positivity) hx.1
  have sr : 0 < squareRadius x := Real.sqrt_pos.mp rad
  refine ⟨d,vec,scalar,?_⟩
  exact fixedPoint _ (2^((1:ℝ)/2+ActualPrimary.h)*
    BaseExterior.nominalHeatNormalization ActualPrimary.nominal) _ _ _ (by positivity)
    data.exponent_small.1 ht sr (agree x hx)
end WardShell
