import Stretch
import Selected


open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization Filter
open scoped Topology
namespace WardShell

-- The normalization and both velocity fields come from the same selection.
theorem selectedNoStretch :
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
          stretchingDensity (pullOA u t) x = 0 := by
  obtain ⟨a, f, hc, data, sign, growth⟩ := selectedGrowth
  refine ⟨a, f, hc, data, sign, growth, ?_⟩
  intro r b hr _hb far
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
  filter_upwards [late,self_mem_nhdsWithin] with t agree ht
  change 0 < t at ht
  intro x hx
  have eq := agree x hx
  have rad : 0 < radiusXY x.1 := lt_of_lt_of_le (by positivity) hx.1
  have d := (swirlDiff (BaseExterior.nominalHeatNormalization ActualPrimary.nominal)
    _ t x data.exponent_small.1 ht rad).congr_of_eventuallyEq eq
  exact ⟨d, swirlNoStretch _ _ _ d eq⟩
end WardShell
