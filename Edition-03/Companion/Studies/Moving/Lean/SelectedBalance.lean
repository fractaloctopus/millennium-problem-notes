import Balance
import Diffusion
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization Filter
open scoped ContDiff Topology
namespace WardShell

theorem smoothAxialOfSmooth (U : Point3 → Point3) (hu : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (axialField U) := by
  have part (f : Point3 → ℝ → ℝ) (g : Point3 → ℝ)
      (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun x => deriv (f x) (g x)) := by
    have der := ContDiff.fderiv (f := f) hf hg (by simp)
    exact der.clm_apply contDiff_const
  unfold axialField curl3
  apply ContDiff.sub
  all_goals
    apply part
    · unfold Function.uncurry
      fun_prop
    · fun_prop

theorem smoothAxial (u : VelocityField) (p : PressureField) (f : VelocityField) (K : Set Space)
    (candidate : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ContDiff ℝ ∞ (axialField (pullOA u t)) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht1
  change 0 < t at ht
  change t < 1 at ht1
  have it : 1-t ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  apply smoothAxialOfSmooth
  · have g : ContDiff ℝ ∞ (fun x : Space => u (1-t,x)) := by
      apply contDiff_iff_contDiffAt.mpr
      intro x
      exact (smooth_at_interior candidate.velocity_smooth it x).comp x
        (f := fun y : Space => (1-t,y)) (by fun_prop)
    have d : ContDiff ℝ ∞ toOA := by unfold toOA; fun_prop
    have b : ContDiff ℝ ∞ fromOA := by
      exact (((AxisymmetricFields.projection 0).contDiff.prodMk
        (AxisymmetricFields.projection 1).contDiff).prodMk (AxisymmetricFields.projection 2).contDiff)
    exact b.comp (g.comp d)

theorem selectedBalance :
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
          0 < 2*w*L ∧
          let E := lap3 (fun y => vortSq (pullOA u t) y / 2) x
          let D := dissipation (pullOA u t) x
          0 ≤ D ∧ D < E ∧ E - D = w*L ∧
          HasDerivAt (fun v => vortSq (pullOA u (1-v)) x / 2) (E-D) (1-t) := by
  obtain ⟨a, f, hc, data, sign, growth, prev⟩ := selectedDiffusion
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
  have late := lateOA _ _ _ _ _ _ _ _ r b data.exponent_small.1 data.exponent_small.2
    (data.edges_ordered.1.trans data.edges_ordered.2) data.scale_positive hr far
    data.decomposition ext loc
  filter_upwards [late,prev r b hr hb far,smoothAxial _ _ _ _ hc] with t agree ns sm
  intro x hx
  obtain ⟨d,v,s,neg,ln,dd,dt,pos⟩ := ns x hx
  refine ⟨d,v,s,neg,ln,dd,dt,pos,?_⟩
  have bal := shellBalance _ x _ sm (agree x hx)
  dsimp only
  refine ⟨by unfold dissipation gradSq; positivity, ?_, ?_, ?_⟩
  · rw [bal]
    exact lt_add_of_pos_right _ (mul_pos_of_neg_of_neg neg ln)
  · rw [bal,add_sub_cancel_left]
  · rw [bal,add_sub_cancel_left]
    convert dt.div_const 2 using 1
    all_goals first | rfl | ring
end WardShell
