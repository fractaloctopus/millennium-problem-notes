import ActualSign
import NavierStokes.LocalPaperHeat

open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization Filter
open scoped Topology
namespace WardShell

-- The normalization and both velocity fields come from the same selection.
theorem selectedGrowth :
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
      0 < C ∧ Tendsto (fun t => Real.sqrt t * enstrophy (vortSq (pullOA u t))) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨a, hs, _, hr⟩ := LocalResidualFlatness.selected_schedule
  obtain ⟨f, hc⟩ := LocalScheduleWitness.selected_compact_candidate hs
  have data := LocalPaper.properties_of_schedule hs hr
  have xpos := data.edges_ordered.1.trans data.edges_ordered.2
  refine ⟨a, f, hc, data, actualSign, ?_⟩
  refine candidateLimit _ _ _ _ _ _ _ hc _ _ _ _ data.exponent_small.1 data.exponent_small.2
    xpos data.scale_positive actualSign data.decomposition ?_ ?_
  · intro w ht hq hx _
    exact ⟨(data.exterior w ht hq hx).1, (data.exterior_radial_form ht hq hx).2.1⟩
  · refine ⟨SpatialLocalization.plateau, SpatialLocalization.isOpen_plateau,
      SpatialLocalization.zero_mem_plateau, ?_⟩
    intro t ht x hx
    exact LocalAngularGrowth.localized_eq_raw ht.1 hx

end WardShell
